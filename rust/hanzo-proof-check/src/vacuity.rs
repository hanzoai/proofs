use std::collections::BTreeMap;
use std::fs;
use std::io;
use std::path::Path;

use crate::lean::{
    collect_lean_files, normalized_relative, parse_decl_header, strip_comments_compact,
    strip_comments_preserve_lines, DeclKind,
};

/// A vacuous declaration finding.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VacuousFinding {
    pub rel_path: String,
    pub line: usize,
    pub kind: DeclKind,
    pub name: String,
    pub reason: &'static str,
}

/// An unproved goal (`sorry` or `admit`) outside comments/strings.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OpenGoalFinding {
    pub rel_path: String,
    pub line: usize,
    pub text: String,
}

/// Full report produced by a vacuity scan over a Lean directory.
#[derive(Debug, Clone, Default)]
pub struct VacuityReport {
    pub files_scanned: usize,
    pub vacuous: Vec<VacuousFinding>,
    pub open_goals: Vec<OpenGoalFinding>,
    pub custom_axioms: usize,
}

impl VacuityReport {
    /// Names of axioms that state `True` (used by strict axiom audit).
    pub fn true_axioms(&self) -> Vec<String> {
        self.vacuous
            .iter()
            .filter(|f| f.kind == DeclKind::Axiom && f.reason == "states True")
            .map(|f| f.name.clone())
            .collect()
    }

    pub fn has_failures(&self) -> bool {
        !self.vacuous.is_empty() || !self.open_goals.is_empty()
    }
}

/// A parsed top-level declaration slice from a Lean source file.
#[derive(Debug, Clone)]
pub struct Declaration {
    pub line: usize,
    pub kind: DeclKind,
    pub name: String,
    pub body: String,
}

/// Extract top-level declarations from Lean source text, ignoring declaration
/// keywords that appear inside block or line comments.
pub fn extract_declarations(source: &str) -> Vec<Declaration> {
    let raw_lines: Vec<&str> = source.lines().collect();
    let clean_lines = strip_comments_preserve_lines(source);
    let mut starts: Vec<(usize, DeclKind, String)> = Vec::new();

    for (idx, clean_line) in clean_lines.iter().enumerate() {
        if let Some((kind, name)) = parse_decl_header(clean_line) {
            starts.push((idx, kind, name));
        }
    }

    let mut decls = Vec::with_capacity(starts.len());
    for (n, (start_idx, kind, name)) in starts.iter().enumerate() {
        let end_idx = if n + 1 < starts.len() {
            starts[n + 1].0
        } else {
            raw_lines.len()
        };
        let slice_end = end_idx.min(raw_lines.len());
        let body = if *start_idx < slice_end {
            raw_lines[*start_idx..slice_end].join("\n")
        } else {
            String::new()
        };
        decls.push(Declaration {
            line: start_idx + 1,
            kind: *kind,
            name: name.clone(),
            body,
        });
    }

    decls
}

/// Split a Lean statement on top-level `→` (or ASCII `->`), ignoring arrows
/// nested inside `(...)`, `[...]`, or `{...}`.
pub fn split_top_level_arrows(stated: &str) -> Vec<String> {
    let mut parts = Vec::new();
    let mut depth: i32 = 0;
    let mut start = 0;
    let bytes = stated.as_bytes();
    let mut i = 0;

    while i < bytes.len() {
        let ch = stated[i..].chars().next().unwrap();
        match ch {
            '(' | '[' | '{' => {
                depth += 1;
                i += 1;
            }
            ')' | ']' | '}' => {
                depth -= 1;
                i += 1;
            }
            '→' if depth == 0 => {
                parts.push(stated[start..i].trim().to_string());
                i += ch.len_utf8();
                start = i;
            }
            '-' if depth == 0 && i + 1 < bytes.len() && bytes[i + 1] == b'>' => {
                parts.push(stated[start..i].trim().to_string());
                i += 2;
                start = i;
            }
            _ => {
                i += ch.len_utf8();
            }
        }
    }

    parts.push(stated[start..].trim().to_string());
    parts
}

/// Strip the declaration header up to the top-level `:` type separator (at
/// bracket depth 0) so the first hypothesis after `:` is comparable to the
/// conclusion in `theorem foo : P → Q → P`.
fn strip_type_header(stated: &str) -> &str {
    let mut depth: i32 = 0;
    let bytes = stated.as_bytes();
    let mut i = 0;

    while i < bytes.len() {
        let ch = stated[i..].chars().next().unwrap();
        match ch {
            '(' | '[' | '{' => {
                depth += 1;
                i += 1;
            }
            ')' | ']' | '}' => {
                depth -= 1;
                i += 1;
            }
            ':' if depth == 0 => {
                // Skip `:=` (already split) and `::` (list cons).
                let next = bytes.get(i + 1).copied();
                if next != Some(b'=') && next != Some(b':') {
                    return stated[i + 1..].trim();
                }
                i += 1;
            }
            '→' if depth == 0 => {
                // Encountered an arrow before a top-level `:`, keep whole string.
                return stated;
            }
            _ => {
                i += ch.len_utf8();
            }
        }
    }

    stated
}

/// Collapse all runs of whitespace to a single ASCII space and trim.
fn collapse_ws(s: &str) -> String {
    s.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// Classify a single declaration body as vacuous, returning the reason if so.
///
/// For `def`, the claim is the body after the first `:=`.
/// For `axiom`, `theorem`, and `lemma`, the claim is everything before `:=`.
pub fn check_vacuous(body: &str, kind: DeclKind) -> Option<&'static str> {
    let text = strip_comments_compact(body);
    let stated_raw = if kind == DeclKind::Def {
        if let Some((_, rhs)) = text.split_once(":=") {
            rhs
        } else {
            text.as_str()
        }
    } else if let Some((lhs, _)) = text.split_once(":=") {
        lhs
    } else {
        text.as_str()
    };
    let stated = stated_raw.trim_end();

    // 1. `... True` — provable by `trivial`, constrains nothing.
    if ends_with_true(stated) {
        return Some("states True");
    }

    // 2. `∃ x, <expr> = x` (or `x = <expr>`) — provable by `⟨_, rfl⟩`.
    if is_provable_by_rfl(stated) {
        return Some("is provable by rfl");
    }

    // 3. `P → ... → P` — conclusion restates one of its own hypotheses (>12 chars).
    let type_part = if kind == DeclKind::Def {
        stated
    } else {
        strip_type_header(stated)
    };
    let parts = split_top_level_arrows(type_part);
    if parts.len() > 1 {
        let concl = collapse_ws(parts.last().unwrap());
        if concl.len() > 12 {
            for hyp in &parts[..parts.len() - 1] {
                if collapse_ws(hyp) == concl {
                    return Some("restates a hypothesis");
                }
            }
        }
    }

    None
}

/// Matches Python `re.search(r"(?:^|[\s(,])True\s*$", stated)`.
fn ends_with_true(stated: &str) -> bool {
    let s = stated.trim_end();
    if let Some(prefix) = s.strip_suffix("True") {
        match prefix.chars().next_back() {
            None => true,
            Some(c) => c.is_whitespace() || c == '(' || c == ',',
        }
    } else {
        false
    }
}

/// Detect `∃ (x : T), lhs = rhs` or `∃ x, lhs = rhs` where `x` is one of the
/// two sides of `=` and `lhs != rhs`.
fn is_provable_by_rfl(stated: &str) -> bool {
    // Check after every `∃` quantifier occurrence.
    let mut search_from = 0;
    while let Some(rel_idx) = stated[search_from..].find('∃') {
        let after_exists = &stated[search_from + rel_idx + '∃'.len_utf8()..];
        if check_exists_rfl(after_exists) {
            return true;
        }
        search_from += rel_idx + '∃'.len_utf8();
    }

    // Also support ASCII `exists` keyword as a standalone word.
    let mut pos = 0;
    while let Some(rel_idx) = stated[pos..].find("exists") {
        let abs_idx = pos + rel_idx;
        let before_ok = abs_idx == 0
            || !is_word_byte(stated.as_bytes()[abs_idx - 1]);
        let after_idx = abs_idx + "exists".len();
        let after_ok = stated
            .as_bytes()
            .get(after_idx)
            .is_some_and(|b| b.is_ascii_whitespace());
        if before_ok && after_ok && check_exists_rfl(&stated[after_idx..]) {
            return true;
        }
        pos = after_idx;
    }

    false
}

fn check_exists_rfl(after_exists: &str) -> bool {
    let mut s = after_exists.trim_start();
    if let Some(stripped) = s.strip_prefix('(') {
        s = stripped.trim_start();
    }

    let raw_start = s;
    let has_leading_underscore = s.starts_with('_');
    if has_leading_underscore {
        s = &s[1..];
    }

    // Variable identifier: `[A-Za-z][A-Za-z0-9_']*`
    let mut chars = s.char_indices();
    let Some((_, first)) = chars.next() else {
        return false;
    };
    if !first.is_ascii_alphabetic() {
        return false;
    }
    let mut end = first.len_utf8();
    for (idx, ch) in chars {
        if ch.is_ascii_alphanumeric() || ch == '_' || ch == '\'' {
            end = idx + ch.len_utf8();
        } else {
            break;
        }
    }
    let var = &s[..end];
    let raw_var = if has_leading_underscore {
        &raw_start[..end + 1]
    } else {
        var
    };

    let after_var = s[end..].trim_start();
    let concl = if let Some(rest) = after_var.strip_prefix(',') {
        // Untyped binder: `∃ x, lhs = rhs`
        rest.trim()
    } else if after_var.starts_with(':') || after_var.starts_with(')') {
        // Typed or parenthesized binder: `∃ (x : T), lhs = rhs` or `∃ x : T, lhs = rhs`
        let Some(comma_idx) = after_var.find(',') else {
            return false;
        };
        after_var[comma_idx + 1..].trim()
    } else {
        return false;
    };

    // Split conclusion on single `=` (not `==`, `<=`, `>=`, `!=`, `:=`).
    let sides = split_single_eq(concl);
    if sides.len() == 2 {
        let lhs = sides[0].trim();
        let rhs = sides[1].trim();
        if lhs != rhs && (lhs == var || rhs == var || lhs == raw_var || rhs == raw_var) {
            return true;
        }
    }
    false
}

fn split_single_eq(s: &str) -> Vec<&str> {
    let bytes = s.as_bytes();
    let mut parts = Vec::new();
    let mut start = 0;
    let mut i = 0;

    while i < bytes.len() {
        if bytes[i] == b'=' {
            let prev = if i > 0 { Some(bytes[i - 1]) } else { None };
            let next = bytes.get(i + 1).copied();
            let is_compound = matches!(prev, Some(b'<' | b'>' | b'!' | b':' | b'='))
                || matches!(next, Some(b'='));
            if !is_compound {
                parts.push(&s[start..i]);
                start = i + 1;
            }
        }
        i += 1;
    }
    parts.push(&s[start..]);
    parts
}

fn is_word_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

/// Check if a comment-stripped line contains `sorry` or `admit` as a whole word
/// outside double-quoted string literals.
pub fn contains_open_goal(line: &str) -> bool {
    contains_word_outside_strings(line, "sorry") || contains_word_outside_strings(line, "admit")
}

fn contains_word_outside_strings(line: &str, word: &str) -> bool {
    let bytes = line.as_bytes();
    let wbytes = word.as_bytes();
    let wlen = wbytes.len();
    let mut i = 0;
    let mut in_string = false;

    while i < bytes.len() {
        if in_string {
            if bytes[i] == b'\\' && i + 1 < bytes.len() {
                i += 2;
                continue;
            }
            if bytes[i] == b'"' {
                in_string = false;
            }
            i += 1;
            continue;
        }
        if bytes[i] == b'"' {
            in_string = true;
            i += 1;
            continue;
        }
        if i + wlen <= bytes.len() && &bytes[i..i + wlen] == wbytes {
            let before_ok = i == 0 || !is_word_byte(bytes[i - 1]);
            let after_ok = i + wlen == bytes.len() || !is_word_byte(bytes[i + wlen]);
            if before_ok && after_ok {
                return true;
            }
        }
        i += 1;
    }
    false
}

/// Scan a single source string (given its relative path) into `report`.
pub fn scan_source(rel_path: &str, source: &str, report: &mut VacuityReport) {
    report.files_scanned += 1;

    for decl in extract_declarations(source) {
        if decl.kind == DeclKind::Axiom {
            report.custom_axioms += 1;
        }
        if let Some(reason) = check_vacuous(&decl.body, decl.kind) {
            report.vacuous.push(VacuousFinding {
                rel_path: rel_path.to_string(),
                line: decl.line,
                kind: decl.kind,
                name: decl.name,
                reason,
            });
        }
    }

    for (idx, line) in strip_comments_preserve_lines(source).iter().enumerate() {
        if contains_open_goal(line) {
            report.open_goals.push(OpenGoalFinding {
                rel_path: rel_path.to_string(),
                line: idx + 1,
                text: line.trim().to_string(),
            });
        }
    }
}

/// Scan all `*.lean` files under `root` and return a `VacuityReport`.
pub fn scan_directory(root: &Path) -> io::Result<VacuityReport> {
    let files = collect_lean_files(root)?;
    let mut report = VacuityReport::default();

    for path in files {
        let rel = normalized_relative(&path, root);
        let bytes = fs::read(&path)?;
        let source = String::from_utf8_lossy(&bytes);
        scan_source(&rel, &source, &mut report);
    }

    Ok(report)
}

/// Run the `vacuity` command, printing findings and summary.
/// Returns `Ok(exit_code)`.
pub fn run_vacuity(root: &Path, strict: bool) -> io::Result<i32> {
    let report = scan_directory(root)?;

    let mut by_kind: BTreeMap<&'static str, usize> = BTreeMap::new();
    for f in &report.vacuous {
        *by_kind.entry(f.kind.as_str()).or_insert(0) += 1;
        println!("{}:{}: {} {} {}", f.rel_path, f.line, f.kind.as_str(), f.name, f.reason);
    }
    for g in &report.open_goals {
        println!("{}:{}: unproved goal: {}", g.rel_path, g.line, g.text);
    }

    if !report.vacuous.is_empty() || !report.open_goals.is_empty() {
        println!();
    }

    print!("vacuous declarations: {}", report.vacuous.len());
    if !by_kind.is_empty() {
        let breakdown = by_kind
            .iter()
            .map(|(k, n)| format!("{k} {n}"))
            .collect::<Vec<_>>()
            .join(", ");
        println!(" ({breakdown})");
    } else {
        println!();
    }
    println!("unproved goals:       {}", report.open_goals.len());
    println!("custom axioms:        {}", report.custom_axioms);
    println!("lean files scanned:   {}", report.files_scanned);

    if strict && report.has_failures() {
        Ok(1)
    } else {
        Ok(0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lean::{strip_block_comments, strip_comments_compact};

    #[test]
    fn strips_nested_block_and_line_comments_without_false_flagging_prose() {
        let src = r#"
/-!
  Module docs mentioning sorry and admit in prose.
  /- Nested comment with another sorry and
     theorem fake_vacuous : True := trivial
  -/
  Still inside outer comment: admit!
-/
-- Line comment mentioning sorry and /- fake opener
theorem real_add_comm (a b : Nat) : a + b = b + a := by
  omega -- another sorry in comment
"#;
        let stripped = strip_comments_compact(src);
        assert!(!stripped.contains("sorry"), "stripped still had sorry: {stripped}");
        assert!(!stripped.contains("admit"), "stripped still had admit: {stripped}");
        assert!(!stripped.contains("fake_vacuous"));
        assert!(stripped.contains("theorem real_add_comm"));

        // Verify slash-dash-slash (`/-/`) opens a comment rather than closing it.
        let nested_edge = "a /-/ inner -/ b";
        assert_eq!(strip_block_comments(nested_edge, false), "a   b");

        let mut report = VacuityReport::default();
        scan_source("Test/Comments.lean", src, &mut report);
        assert!(report.vacuous.is_empty());
        assert!(report.open_goals.is_empty());
        assert_eq!(report.custom_axioms, 0);
    }

    #[test]
    fn catches_states_true_for_axiom_theorem_and_prop_def() {
        let src = r#"
axiom mlwe_b_hard : forall (n : Nat), True

theorem trivial_claim : True := trivial

def TSUFBound : Prop := ∃ _a : Nat, True
"#;
        let mut report = VacuityReport::default();
        scan_source("Test/True.lean", src, &mut report);
        assert_eq!(report.custom_axioms, 1);
        assert_eq!(report.vacuous.len(), 3);
        assert_eq!(report.vacuous[0].name, "mlwe_b_hard");
        assert_eq!(report.vacuous[0].reason, "states True");
        assert_eq!(report.vacuous[1].name, "trivial_claim");
        assert_eq!(report.vacuous[1].reason, "states True");
        assert_eq!(report.vacuous[2].name, "TSUFBound");
        assert_eq!(report.vacuous[2].reason, "states True");
    }

    #[test]
    fn catches_exists_provable_by_rfl() {
        let untyped = "theorem rfl_untyped (f : Nat -> Nat) (a : Nat) : ∃ x, f a = x := ⟨_, rfl⟩";
        assert_eq!(
            check_vacuous(untyped, DeclKind::Theorem),
            Some("is provable by rfl")
        );

        let typed = "theorem rfl_typed (f : Nat -> Nat) (a : Nat) : ∃ (x : Nat), f a = x := ⟨_, rfl⟩";
        assert_eq!(
            check_vacuous(typed, DeclKind::Theorem),
            Some("is provable by rfl")
        );

        let symmetric = "theorem rfl_lhs (f : Nat -> Nat) (a : Nat) : ∃ x : Nat, x = f a := ⟨_, rfl⟩";
        assert_eq!(
            check_vacuous(symmetric, DeclKind::Theorem),
            Some("is provable by rfl")
        );

        // Non-vacuous existential where `x` appears inside an expression on both sides.
        let genuine = "theorem genuine_exists (a : Nat) : ∃ x : Nat, x + 1 = a + 1 := ⟨a, rfl⟩";
        assert_eq!(check_vacuous(genuine, DeclKind::Theorem), None);
    }

    #[test]
    fn catches_restates_hypothesis_and_ignores_short_function_types() {
        let tautology = r#"
theorem restate_hyp : (∀ n : Nat, f n = g n) → (x > 0) → (∀ n : Nat, f n = g n) := by
  intro h _
  exact h
"#;
        assert_eq!(
            check_vacuous(tautology, DeclKind::Theorem),
            Some("restates a hypothesis")
        );

        let arrow_ascii = r#"
lemma restate_ascii : (a + b + c = d + e + f) -> (k > 1) -> (a + b + c = d + e + f) := by
  intro h _
  exact h
"#;
        assert_eq!(
            check_vacuous(arrow_ascii, DeclKind::Lemma),
            Some("restates a hypothesis")
        );

        // Short function type `Nat → Nat` must NOT be flagged.
        let fn_type = "axiom nat_endo : Nat → Nat";
        assert_eq!(check_vacuous(fn_type, DeclKind::Axiom), None);
    }

    #[test]
    fn catches_real_sorry_and_admit_only() {
        let src = r#"
theorem unfinished_one (n : Nat) : n + 0 = n := by
  sorry

lemma unfinished_two (n : Nat) : n = n := by
  admit

def not_a_sorry : String := "sorry, try again"
def sorry_helper (x : Nat) : Nat := x + 1
def admitted_count (x : Nat) : Nat := x
"#;
        let mut report = VacuityReport::default();
        scan_source("Test/Goals.lean", src, &mut report);
        assert_eq!(report.open_goals.len(), 2);
        assert_eq!(report.open_goals[0].line, 3);
        assert_eq!(report.open_goals[0].text, "sorry");
        assert_eq!(report.open_goals[1].line, 6);
        assert_eq!(report.open_goals[1].text, "admit");
    }

    #[test]
    fn passes_genuine_non_vacuous_theorems_and_modifiers() {
        let src = r#"
@[simp] private theorem add_zero_right (n : Nat) : n + 0 = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [Nat.succ_add, ih]

noncomputable protected lemma mul_comm_pos (a b : Nat) : a * b = b * a := by
  exact Nat.mul_comm a b

def square (n : Nat) : Nat := n * n
"#;
        let mut report = VacuityReport::default();
        scan_source("Test/Genuine.lean", src, &mut report);
        assert!(report.vacuous.is_empty(), "unexpected vacuous: {:?}", report.vacuous);
        assert!(report.open_goals.is_empty());
        assert_eq!(report.custom_axioms, 0);
    }
}
