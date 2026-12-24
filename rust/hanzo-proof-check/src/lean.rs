use std::fs;
use std::io;
use std::path::{Component, Path, PathBuf};

/// Top-level Lean 4 declaration kinds tracked by the vacuity and axiom audits.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DeclKind {
    Axiom,
    Def,
    Lemma,
    Theorem,
}

impl DeclKind {
    pub fn as_str(self) -> &'static str {
        match self {
            DeclKind::Axiom => "axiom",
            DeclKind::Def => "def",
            DeclKind::Lemma => "lemma",
            DeclKind::Theorem => "theorem",
        }
    }
}

/// Recursively discover all `*.lean` source files under `root`, skipping
/// `lakefile.lean`, any path inside `.lake/`, and temporary axiom query files.
/// Returned paths are sorted deterministically by normalized relative path.
pub fn collect_lean_files(root: &Path) -> io::Result<Vec<PathBuf>> {
    let mut files = Vec::new();
    collect_lean_files_inner(root, &mut files)?;
    files.sort_by(|a, b| {
        let ra = normalized_relative(a, root);
        let rb = normalized_relative(b, root);
        ra.cmp(&rb)
    });
    Ok(files)
}

fn collect_lean_files_inner(dir: &Path, out: &mut Vec<PathBuf>) -> io::Result<()> {
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let path = entry.path();
        let file_name = entry.file_name();
        let name_str = file_name.to_string_lossy();

        if name_str == ".lake" {
            continue;
        }

        let file_type = entry.file_type()?;
        if file_type.is_dir() {
            collect_lean_files_inner(&path, out)?;
        } else if file_type.is_file() {
            if path.extension().and_then(|e| e.to_str()) != Some("lean") {
                continue;
            }
            if matches!(
                name_str.as_ref(),
                "lakefile.lean" | "axioms_query.lean" | "axioms_query_rs.lean"
            ) {
                continue;
            }
            if has_lake_component(&path) {
                continue;
            }
            out.push(path);
        }
    }
    Ok(())
}

fn has_lake_component(path: &Path) -> bool {
    path.components().any(|c| match c {
        Component::Normal(s) => s == ".lake",
        _ => false,
    })
}

/// Return a forward-slash relative path string from `root` to `path`.
pub fn normalized_relative(path: &Path, root: &Path) -> String {
    let rel = path.strip_prefix(root).unwrap_or(path);
    rel.components()
        .map(|c| c.as_os_str().to_string_lossy())
        .collect::<Vec<_>>()
        .join("/")
}

/// Convert a `.lean` file path under `root` to its dotted Lean module name.
pub fn module_name(path: &Path, root: &Path) -> String {
    let rel = path.strip_prefix(root).unwrap_or(path).with_extension("");
    rel.components()
        .map(|c| c.as_os_str().to_string_lossy())
        .collect::<Vec<_>>()
        .join(".")
}

/// Strip Lean 4 block comments (`/- ... -/`, including doc comments `/-- ... -/`
/// and arbitrarily nested block comments) while respecting string literals and
/// `--` line comments so `-- /-` does not open a block comment.
///
/// When `preserve_newlines` is `true`, each newline inside a block comment is
/// preserved so 1-based line numbers remain aligned with the original source.
/// When `false`, each top-level block comment is replaced by a single space.
pub fn strip_block_comments(text: &str, preserve_newlines: bool) -> String {
    let bytes = text.as_bytes();
    let len = bytes.len();
    let mut out = String::with_capacity(len);
    let mut i = 0;
    let mut depth: usize = 0;
    let mut in_string = false;

    while i < len {
        if depth == 0 {
            if in_string {
                if bytes[i] == b'\\' && i + 1 < len {
                    // Copy backslash + escaped UTF-8 char verbatim.
                    out.push('\\');
                    i += 1;
                    let ch = text[i..].chars().next().unwrap();
                    out.push(ch);
                    i += ch.len_utf8();
                    continue;
                }
                if bytes[i] == b'"' {
                    in_string = false;
                    out.push('"');
                    i += 1;
                    continue;
                }
                let ch = text[i..].chars().next().unwrap();
                out.push(ch);
                i += ch.len_utf8();
                continue;
            }

            // Line comment `-- ...`: copy through end-of-line so `/-` inside a
            // line comment never opens a block comment.
            if bytes[i] == b'-' && i + 1 < len && bytes[i + 1] == b'-' {
                let start = i;
                while i < len && bytes[i] != b'\n' {
                    i += 1;
                }
                out.push_str(&text[start..i]);
                continue;
            }

            // Block comment opener `/-` (also covers `/--` and `/-!`).
            if bytes[i] == b'/' && i + 1 < len && bytes[i + 1] == b'-' {
                depth = 1;
                if !preserve_newlines {
                    out.push(' ');
                }
                i += 2;
                continue;
            }

            if bytes[i] == b'"' {
                in_string = true;
                out.push('"');
                i += 1;
                continue;
            }

            let ch = text[i..].chars().next().unwrap();
            out.push(ch);
            i += ch.len_utf8();
        } else {
            // Inside a block comment: track nested `/-` and `-/` accurately.
            if bytes[i] == b'/' && i + 1 < len && bytes[i + 1] == b'-' {
                depth += 1;
                i += 2;
            } else if bytes[i] == b'-' && i + 1 < len && bytes[i + 1] == b'/' {
                depth -= 1;
                i += 2;
            } else {
                if preserve_newlines && bytes[i] == b'\n' {
                    out.push('\n');
                }
                i += 1;
            }
        }
    }

    out
}

/// Strip a `-- ...` line comment from a single line, ignoring `--` inside
/// double-quoted string literals.
pub fn strip_line_comment(line: &str) -> &str {
    let bytes = line.as_bytes();
    let len = bytes.len();
    let mut i = 0;
    let mut in_string = false;

    while i < len {
        if in_string {
            if bytes[i] == b'\\' && i + 1 < len {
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
        if bytes[i] == b'-' && i + 1 < len && bytes[i + 1] == b'-' {
            return &line[..i];
        }
        i += 1;
    }

    line
}

/// Strip block comments and line comments, dropping blank lines (matching
/// `vacuity.py`'s `strip()`).
pub fn strip_comments_compact(text: &str) -> String {
    let no_blocks = strip_block_comments(text, false);
    no_blocks
        .lines()
        .map(strip_line_comment)
        .filter(|ln| !ln.trim().is_empty())
        .collect::<Vec<_>>()
        .join("\n")
}

/// Strip block comments and line comments while preserving 1-based line indices.
pub fn strip_comments_preserve_lines(text: &str) -> Vec<String> {
    let no_blocks = strip_block_comments(text, true);
    no_blocks
        .lines()
        .map(|ln| strip_line_comment(ln).to_string())
        .collect()
}

const MODIFIERS: &[&str] = &[
    "private",
    "protected",
    "noncomputable",
    "partial",
    "unsafe",
    "scoped",
    "local",
    "nonrec",
];

/// Parse a top-level Lean declaration header starting at column 0:
///
/// `^(?:@\[[^\]]*\]\s*)*(?:private |protected |noncomputable |partial |unsafe |scoped |local |nonrec )*(axiom|theorem|lemma|def)\s+([A-Za-z_][A-Za-z0-9_.'!?]*)`
pub fn parse_decl_header(line: &str) -> Option<(DeclKind, String)> {
    let mut rest = line;

    // Leading attributes `@[...]` followed by optional whitespace.
    while let Some(after_at) = rest.strip_prefix("@[") {
        let close = after_at.find(']')?;
        rest = after_at[close + 1..].trim_start_matches(|c: char| c.is_ascii_whitespace());
    }

    // Leading declaration modifiers followed by whitespace.
    loop {
        let mut matched = false;
        for &m in MODIFIERS {
            if let Some(after_mod) = rest.strip_prefix(m) {
                if after_mod.starts_with(|c: char| c == ' ' || c == '\t') {
                    rest = after_mod.trim_start_matches(|c: char| c == ' ' || c == '\t');
                    matched = true;
                    break;
                }
            }
        }
        if !matched {
            break;
        }
    }

    // Declaration keyword followed by at least one whitespace character.
    let (kind, after_kw) = if let Some(r) = rest.strip_prefix("axiom") {
        (DeclKind::Axiom, r)
    } else if let Some(r) = rest.strip_prefix("theorem") {
        (DeclKind::Theorem, r)
    } else if let Some(r) = rest.strip_prefix("lemma") {
        (DeclKind::Lemma, r)
    } else if let Some(r) = rest.strip_prefix("def") {
        (DeclKind::Def, r)
    } else {
        return None;
    };

    if !after_kw.starts_with(|c: char| c.is_ascii_whitespace()) {
        return None;
    }
    let ident_start = after_kw.trim_start_matches(|c: char| c.is_ascii_whitespace());
    let name = take_decl_ident(ident_start)?;
    Some((kind, name.to_string()))
}

fn take_decl_ident(s: &str) -> Option<&str> {
    let mut chars = s.char_indices();
    let (_, first) = chars.next()?;
    if !(first.is_ascii_alphabetic() || first == '_') {
        return None;
    }
    let mut end = first.len_utf8();
    for (idx, ch) in chars {
        if ch.is_ascii_alphanumeric() || matches!(ch, '_' | '.' | '\'' | '!' | '?') {
            end = idx + ch.len_utf8();
        } else {
            break;
        }
    }
    Some(&s[..end])
}

/// Parse `^namespace\s+([A-Za-z_][A-Za-z0-9_.']*)`.
pub fn parse_namespace_line(line: &str) -> Option<&str> {
    let after = line.strip_prefix("namespace")?;
    if !after.starts_with(|c: char| c.is_ascii_whitespace()) {
        return None;
    }
    take_scope_ident(after.trim_start_matches(|c: char| c.is_ascii_whitespace()))
}

/// Parse `^end\s+([A-Za-z_][A-Za-z0-9_.']*)`.
pub fn parse_end_line(line: &str) -> Option<&str> {
    let after = line.strip_prefix("end")?;
    if !after.starts_with(|c: char| c.is_ascii_whitespace()) {
        return None;
    }
    take_scope_ident(after.trim_start_matches(|c: char| c.is_ascii_whitespace()))
}

fn take_scope_ident(s: &str) -> Option<&str> {
    let mut chars = s.char_indices();
    let (_, first) = chars.next()?;
    if !(first.is_ascii_alphabetic() || first == '_') {
        return None;
    }
    let mut end = first.len_utf8();
    for (idx, ch) in chars {
        if ch.is_ascii_alphanumeric() || matches!(ch, '_' | '.' | '\'') {
            end = idx + ch.len_utf8();
        } else {
            break;
        }
    }
    Some(&s[..end])
}
