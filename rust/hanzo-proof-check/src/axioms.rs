use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::lean::{
    collect_lean_files, module_name, parse_decl_header, parse_end_line, parse_namespace_line,
    strip_comments_preserve_lines, DeclKind,
};
use crate::vacuity;

/// Ambient Lean 4 logical foundation axioms (not system-specific assumptions).
pub const FOUNDATION: &[&str] = &["propext", "Classical.choice", "Quot.sound"];

/// Strict constructive Satori axiom allowlist: ONLY `propext` and `Quot.sound`
/// (rejects `Classical.choice`, `sorryAx`, `Lean.ofReduceBool`,
/// `Lean.trustCompiler`, and any unlisted or custom axiom).
pub const SATORI_ALLOWLIST: &[&str] = &["propext", "Quot.sound"];

/// Axiom allowlist policy used to classify transitive `#print axioms` output.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AxiomPolicy {
    /// Standard Lean 4 foundation (`{propext, Classical.choice, Quot.sound}`).
    Foundation,
    /// Strict constructive Satori allowlist (`{propext, Quot.sound}` only).
    StrictSatori,
}

impl AxiomPolicy {
    pub fn allowlist(self) -> &'static [&'static str] {
        match self {
            AxiomPolicy::Foundation => FOUNDATION,
            AxiomPolicy::StrictSatori => SATORI_ALLOWLIST,
        }
    }

    pub fn is_allowed(self, axiom: &str) -> bool {
        self.allowlist().contains(&axiom)
    }

    pub fn label(self) -> &'static str {
        match self {
            AxiomPolicy::Foundation => "foundation",
            AxiomPolicy::StrictSatori => "strict-satori ({propext, Quot.sound})",
        }
    }
}

/// RAII guard that removes the temporary query file on drop.
struct TempFileGuard {
    path: PathBuf,
}

impl TempFileGuard {
    fn create(path: PathBuf, contents: &str) -> io::Result<Self> {
        fs::write(&path, contents)?;
        Ok(Self { path })
    }
}

impl Drop for TempFileGuard {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.path);
    }
}

/// Extract `(module, fully_qualified_theorem_name)` pairs from Lean source text,
/// tracking `namespace ...` / `end ...` blocks across comment-stripped lines.
pub fn extract_theorems(module: &str, source: &str) -> Vec<(String, String)> {
    let clean_lines = strip_comments_preserve_lines(source);
    let mut scope: Vec<String> = Vec::new();
    let mut out = Vec::new();

    for line in &clean_lines {
        if let Some(ns) = parse_namespace_line(line) {
            scope.push(ns.to_string());
        } else if let Some(ns) = parse_end_line(line) {
            if scope.last().map(|s| s.as_str()) == Some(ns) {
                scope.pop();
            }
        } else if let Some((kind, name)) = parse_decl_header(line) {
            if matches!(kind, DeclKind::Theorem | DeclKind::Lemma) {
                let mut fq = scope.clone();
                fq.push(name);
                out.push((module.to_string(), fq.join(".")));
            }
        }
    }

    out
}

/// Discover all compiled Lean modules by scanning `<root>/.lake/build/lib/**/*.olean`.
/// Supports both `.lake/build/lib/<Mod>.olean` and Lean 4.11+ `.lake/build/lib/lean/<Mod>.olean`.
pub fn find_built_modules(root: &Path) -> io::Result<BTreeSet<String>> {
    let lib = root.join(".lake").join("build").join("lib");
    let mut mods = BTreeSet::new();
    if !lib.is_dir() {
        return Ok(mods);
    }
    collect_oleans(&lib, &lib, &mut mods)?;
    Ok(mods)
}

fn collect_oleans(dir: &Path, lib_root: &Path, out: &mut BTreeSet<String>) -> io::Result<()> {
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let path = entry.path();
        let ft = entry.file_type()?;
        if ft.is_dir() {
            collect_oleans(&path, lib_root, out)?;
        } else if ft.is_file() && path.extension().and_then(|e| e.to_str()) == Some("olean") {
            let rel = path.strip_prefix(lib_root).unwrap_or(&path).with_extension("");
            let parts: Vec<String> = rel
                .components()
                .map(|c| c.as_os_str().to_string_lossy().into_owned())
                .collect();
            if !parts.is_empty() {
                out.insert(parts.join("."));
                if parts[0] == "lean" && parts.len() > 1 {
                    out.insert(parts[1..].join("."));
                }
            }
        }
    }
    Ok(())
}

/// Build the temporary Lean query script importing every built module and
/// running `#print axioms <name>` for every discovered theorem.
pub fn build_query(theorems: &[(String, String)]) -> String {
    let mods: BTreeSet<&str> = theorems.iter().map(|(m, _)| m.as_str()).collect();
    let mut lines = Vec::with_capacity(mods.len() + theorems.len());
    for m in mods {
        lines.push(format!("import {m}"));
    }
    for (_, name) in theorems {
        lines.push(format!("#print axioms {name}"));
    }
    let mut out = lines.join("\n");
    out.push('\n');
    out
}

/// Parse Lean `#print axioms` output into a map `theorem_name -> set of axioms`.
///
/// Recognizes both:
/// - `'Name' depends on axioms: [propext, Classical.choice, Quot.sound]`
/// - `'Name' does not depend on any axioms`
pub fn parse_print_axioms(output: &str) -> BTreeMap<String, BTreeSet<String>> {
    let mut deps: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut rest = output;

    while let Some(open_quote) = rest.find('\'') {
        let after_open = &rest[open_quote + 1..];
        let Some(close_quote) = after_open.find('\'') else {
            break;
        };
        let name = &after_open[..close_quote];
        let after_name = &after_open[close_quote + 1..];

        if let Some(after_dep) = after_name.strip_prefix(" depends on axioms: [") {
            if let Some(close_bracket) = after_dep.find(']') {
                let inner = &after_dep[..close_bracket];
                let set: BTreeSet<String> = inner
                    .split(',')
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
                    .map(ToOwned::to_owned)
                    .collect();
                deps.insert(name.to_string(), set);
                rest = &after_dep[close_bracket + 1..];
                continue;
            }
        } else if let Some(after_none) = after_name.strip_prefix(" does not depend on any axioms") {
            deps.insert(name.to_string(), BTreeSet::new());
            rest = after_none;
            continue;
        }

        // Advance past this quote and keep scanning.
        rest = &after_open[close_quote + 1..];
    }

    deps
}

/// Classification of `#print axioms` results against Lean's core foundation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AxiomSummary {
    pub total_queried: usize,
    pub proved_outright: BTreeSet<String>,
    pub conditional: BTreeMap<String, BTreeSet<String>>,
    pub axiom_weights: Vec<(String, usize)>,
}

/// Classify parsed theorem dependencies against the given transitive axiom
/// allowlist `policy` (`Foundation` or `StrictSatori`).
pub fn classify_axioms_with_policy(
    deps: &BTreeMap<String, BTreeSet<String>>,
    policy: AxiomPolicy,
) -> AxiomSummary {
    let mut proved_outright = BTreeSet::new();
    let mut conditional: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut weights: BTreeMap<String, usize> = BTreeMap::new();

    for (name, axs) in deps {
        let extra: BTreeSet<String> = axs
            .iter()
            .filter(|a| !policy.is_allowed(a.as_str()))
            .cloned()
            .collect();
        if extra.is_empty() {
            proved_outright.insert(name.clone());
        } else {
            for a in &extra {
                *weights.entry(a.clone()).or_insert(0) += 1;
            }
            conditional.insert(name.clone(), extra);
        }
    }

    let mut axiom_weights: Vec<(String, usize)> = weights.into_iter().collect();
    axiom_weights.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));

    AxiomSummary {
        total_queried: deps.len(),
        proved_outright,
        conditional,
        axiom_weights,
    }
}

/// Classify parsed theorem dependencies into foundation-only vs non-foundation.
#[allow(dead_code)]
pub fn classify_axioms(deps: &BTreeMap<String, BTreeSet<String>>) -> AxiomSummary {
    classify_axioms_with_policy(deps, AxiomPolicy::Foundation)
}

/// Locate the `lake` executable, falling back to `$HOME/.elan/bin/lake`.
fn find_lake_binary() -> PathBuf {
    if let Ok(path_var) = env::var("PATH") {
        for dir in env::split_paths(&path_var) {
            let candidate = dir.join("lake");
            if candidate.is_file() {
                return candidate;
            }
        }
    }
    if let Ok(home) = env::var("HOME") {
        let elan_lake = PathBuf::from(home).join(".elan").join("bin").join("lake");
        if elan_lake.is_file() {
            return elan_lake;
        }
    }
    PathBuf::from("lake")
}

/// Run the `axioms` command against a Lean workspace directory using the
/// default `AxiomPolicy::Foundation` allowlist. Returns `Ok(exit_code)`.
#[allow(dead_code)]
pub fn run_axioms(root: &Path, strict: bool) -> io::Result<i32> {
    run_axioms_with_policy(root, strict, AxiomPolicy::Foundation)
}

/// Run the `axioms` command against a Lean workspace directory using an
/// explicit transitive `AxiomPolicy` (`Foundation` or `StrictSatori`).
/// In `AxiomPolicy::StrictSatori` mode, strict enforcement is always active and
/// only `{propext, Quot.sound}` are permitted.
pub fn run_axioms_with_policy(
    root: &Path,
    strict: bool,
    policy: AxiomPolicy,
) -> io::Result<i32> {
    let enforce_strict = strict || matches!(policy, AxiomPolicy::StrictSatori);
    let root = fs::canonicalize(root)?;
    let files = collect_lean_files(&root)?;

    let mut all_found: Vec<(String, String)> = Vec::new();
    for path in &files {
        let mod_name = module_name(path, &root);
        if matches!(policy, AxiomPolicy::StrictSatori) && !mod_name.starts_with("Satori.") {
            continue;
        }
        let bytes = fs::read(path)?;
        let source = String::from_utf8_lossy(&bytes);
        all_found.extend(extract_theorems(&mod_name, &source));
    }

    let built = find_built_modules(&root)?;
    let mut found: Vec<(String, String)> = Vec::new();
    let mut skipped_set: BTreeSet<String> = BTreeSet::new();
    for (m, n) in all_found {
        if built.contains(&m) {
            found.push((m, n));
        } else {
            skipped_set.insert(m);
        }
    }

    if found.is_empty() {
        eprintln!("no built theorems found; run `lake build` first");
        return Ok(1);
    }

    let skipped: Vec<String> = skipped_set.into_iter().collect();
    if !skipped.is_empty() {
        println!(
            "not queried, module never compiled ({}): {}\n",
            skipped.len(),
            skipped.join(", ")
        );
    }

    let query_path = root.join("axioms_query_rs.lean");
    let query_src = build_query(&found);
    let _guard = TempFileGuard::create(query_path.clone(), &query_src)?;

    let lake_bin = find_lake_binary();
    let output = Command::new(&lake_bin)
        .args(["env", "lean"])
        .arg(&query_path)
        .current_dir(&root)
        .output()
        .map_err(|e| {
            io::Error::new(
                e.kind(),
                format!("failed to execute `{}`: {e}", lake_bin.display()),
            )
        })?;

    // Drop the temp file immediately after `lake env lean` returns.
    drop(_guard);

    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    let deps = parse_print_axioms(&stdout);

    if deps.is_empty() {
        println!("no axiom output. Lean said:\n");
        let combined = format!("{stdout}{stderr}");
        let tail_start = combined
            .char_indices()
            .rev()
            .nth(2999)
            .map(|(i, _)| i)
            .unwrap_or(0);
        println!("{}", &combined[tail_start..]);
        return Ok(1);
    }

    let summary = classify_axioms_with_policy(&deps, policy);

    for (name, extra) in &summary.conditional {
        let joined = extra.iter().cloned().collect::<Vec<_>>().join(", ");
        println!("{name} rests on disallowed axiom(s): {joined}");
    }

    if !summary.conditional.is_empty() {
        println!();
    }
    println!("axiom policy:       {}", policy.label());
    println!("theorems queried:   {}", summary.total_queried);
    println!("proved outright:    {}", summary.proved_outright.len());
    println!("resting on axioms:  {}", summary.conditional.len());

    if !summary.axiom_weights.is_empty() {
        println!("\ndisallowed axioms, by number of theorems resting on them:");
        for (ax, count) in summary.axiom_weights.iter().take(20) {
            println!("  {count:>4}  {ax}");
        }
    }

    if enforce_strict {
        let mut failed = false;

        if !skipped.is_empty() {
            println!(
                "\nstrict failure: {} module(s) were never compiled: {}",
                skipped.len(),
                skipped.join(", ")
            );
            failed = true;
        }

        if !summary.conditional.is_empty() {
            // Also flag if any disallowed axiom is a vacuous `states True` axiom.
            if let Ok(vac_report) = vacuity::scan_directory(&root) {
                let true_axioms: BTreeSet<String> = vac_report.true_axioms().into_iter().collect();
                let vac_deps: Vec<(&String, Vec<&String>)> = summary
                    .conditional
                    .iter()
                    .filter_map(|(thm, axs)| {
                        let hits: Vec<&String> = axs
                            .iter()
                            .filter(|a| {
                                true_axioms.contains(a.as_str())
                                    || a.rsplit('.').next().is_some_and(|short| true_axioms.contains(short))
                            })
                            .collect();
                        if hits.is_empty() {
                            None
                        } else {
                            Some((thm, hits))
                        }
                    })
                    .collect();
                if !vac_deps.is_empty() {
                    println!(
                        "\n{} theorem(s) rest on an axiom that states `True`:",
                        vac_deps.len()
                    );
                    for (thm, hits) in vac_deps {
                        let joined = hits
                            .into_iter()
                            .map(String::as_str)
                            .collect::<Vec<_>>()
                            .join(", ");
                        println!("  {thm} <- {joined}");
                    }
                }
            }

            println!(
                "\nstrict failure: {} theorem(s) depend on axioms outside {} allowlist",
                summary.conditional.len(),
                policy.label()
            );
            failed = true;
        }

        if failed {
            return Ok(1);
        }
    }

    Ok(0)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn extracts_theorems_with_nested_namespaces_and_comments() {
        let src = r#"
/-
namespace Ignored
theorem fake_in_comment : True := trivial
end Ignored
-/
namespace Hanzo
namespace Compute

@[simp] theorem work_conserved (x : Nat) : x = x := rfl
private lemma fee_nonneg (f : Nat) : f ≥ 0 := Nat.zero_le f

end Compute

theorem top_level_in_hanzo : 1 + 1 = 2 := rfl
end Hanzo

theorem outside_ns : 0 = 0 := rfl
"#;
        let found = extract_theorems("Compute.PoAI", src);
        assert_eq!(
            found,
            vec![
                ("Compute.PoAI".to_string(), "Hanzo.Compute.work_conserved".to_string()),
                ("Compute.PoAI".to_string(), "Hanzo.Compute.fee_nonneg".to_string()),
                ("Compute.PoAI".to_string(), "Hanzo.top_level_in_hanzo".to_string()),
                ("Compute.PoAI".to_string(), "outside_ns".to_string()),
            ]
        );
    }

    #[test]
    fn parses_print_axioms_foundation_vs_custom() {
        let lean_out = r#"
'Hanzo.Zap.zero_copy' does not depend on any axioms
'Hanzo.Billing.atomic_conservation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Hanzo.Crypto.post_quantum_binding' depends on axioms: [propext, Hanzo.Crypto.mlwe_hard, Quot.sound]
'Hanzo.Draft.wip_theorem' depends on axioms: [propext, sorryAx]
"#;
        let deps = parse_print_axioms(lean_out);
        assert_eq!(deps.len(), 4);
        assert!(deps["Hanzo.Zap.zero_copy"].is_empty());
        assert_eq!(deps["Hanzo.Billing.atomic_conservation"].len(), 3);

        let summary = classify_axioms(&deps);
        assert_eq!(summary.total_queried, 4);
        assert_eq!(summary.proved_outright.len(), 2);
        assert!(summary.proved_outright.contains("Hanzo.Zap.zero_copy"));
        assert!(summary.proved_outright.contains("Hanzo.Billing.atomic_conservation"));

        assert_eq!(summary.conditional.len(), 2);
        assert_eq!(
            summary.conditional["Hanzo.Crypto.post_quantum_binding"],
            BTreeSet::from(["Hanzo.Crypto.mlwe_hard".to_string()])
        );
        assert_eq!(
            summary.conditional["Hanzo.Draft.wip_theorem"],
            BTreeSet::from(["sorryAx".to_string()])
        );
        assert_eq!(summary.axiom_weights.len(), 2);
    }

    #[test]
    fn strict_satori_allowlist_accepts_only_propext_and_quot_sound() {
        let lean_out = r#"
'Satori.WitnessEncoding.pure_zero' does not depend on any axioms
'Satori.WitnessEncoding.propext_only' depends on axioms: [propext]
'Satori.WitnessEncoding.quot_only' depends on axioms: [Quot.sound]
'Satori.WitnessEncoding.both_allowed' depends on axioms: [propext, Quot.sound]
'Satori.Bad.uses_choice' depends on axioms: [propext, Classical.choice, Quot.sound]
'Satori.Bad.uses_sorry' depends on axioms: [propext, sorryAx]
'Satori.Bad.uses_reduce_bool' depends on axioms: [Lean.ofReduceBool]
'Satori.Bad.uses_trust_compiler' depends on axioms: [Lean.trustCompiler]
'Satori.Bad.uses_custom' depends on axioms: [propext, Satori.Custom.unlisted_cheat]
"#;
        let deps = parse_print_axioms(lean_out);
        let summary = classify_axioms_with_policy(&deps, AxiomPolicy::StrictSatori);

        assert_eq!(summary.total_queried, 9);
        assert_eq!(
            summary.proved_outright,
            BTreeSet::from([
                "Satori.WitnessEncoding.pure_zero".to_string(),
                "Satori.WitnessEncoding.propext_only".to_string(),
                "Satori.WitnessEncoding.quot_only".to_string(),
                "Satori.WitnessEncoding.both_allowed".to_string(),
            ])
        );
        assert_eq!(summary.conditional.len(), 5);
        assert_eq!(
            summary.conditional["Satori.Bad.uses_choice"],
            BTreeSet::from(["Classical.choice".to_string()])
        );
        assert_eq!(
            summary.conditional["Satori.Bad.uses_sorry"],
            BTreeSet::from(["sorryAx".to_string()])
        );
        assert_eq!(
            summary.conditional["Satori.Bad.uses_reduce_bool"],
            BTreeSet::from(["Lean.ofReduceBool".to_string()])
        );
        assert_eq!(
            summary.conditional["Satori.Bad.uses_trust_compiler"],
            BTreeSet::from(["Lean.trustCompiler".to_string()])
        );
        assert_eq!(
            summary.conditional["Satori.Bad.uses_custom"],
            BTreeSet::from(["Satori.Custom.unlisted_cheat".to_string()])
        );
    }

    #[test]
    fn foundation_vs_strict_satori_separates_classical_choice() {
        let lean_out =
            "'Satori.Demo.classical_thm' depends on axioms: [propext, Classical.choice, Quot.sound]\n";
        let deps = parse_print_axioms(lean_out);

        let foundation = classify_axioms_with_policy(&deps, AxiomPolicy::Foundation);
        assert!(foundation.conditional.is_empty());
        assert_eq!(foundation.proved_outright.len(), 1);

        let strict_satori = classify_axioms_with_policy(&deps, AxiomPolicy::StrictSatori);
        assert!(strict_satori.proved_outright.is_empty());
        assert_eq!(
            strict_satori.conditional["Satori.Demo.classical_thm"],
            BTreeSet::from(["Classical.choice".to_string()])
        );
    }
}
