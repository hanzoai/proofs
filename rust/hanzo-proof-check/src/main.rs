#![deny(warnings)]

mod axioms;
mod lean;
mod vacuity;

use std::env;
use std::path::PathBuf;
use std::process::ExitCode;

fn print_usage() {
    eprintln!(
        "hanzo-proof-check {}\n\
         Pure-Rust Lean 4 formal-proof assurance tool (vacuity + axiom audits)\n\n\
         USAGE:\n\
         \x20 hanzo-proof-check vacuity [DIR] [--strict]\n\
         \x20 hanzo-proof-check axioms  [DIR] [--strict] [--strict-satori]\n\
         \x20 hanzo-proof-check all     [DIR] [--strict] [--strict-satori]\n\n\
         OPTIONS:\n\
         \x20 --strict         Exit non-zero on vacuous declarations, sorry/admit,\n\
         \x20                  non-foundation axioms, or uncompiled modules\n\
         \x20 --strict-satori  Enforce strict Satori transitive axiom allowlist\n\
         \x20                  ({{propext, Quot.sound}} only; rejects Classical.choice,\n\
         \x20                  sorryAx, ofReduceBool, trustCompiler, custom axioms)\n\
         \x20 -h, --help       Print this help message\n\
         \x20 -V, --version    Print version",
        env!("CARGO_PKG_VERSION")
    );
}

#[derive(Debug, PartialEq, Eq)]
enum Command {
    Vacuity,
    Axioms,
    All,
}

#[derive(Debug, PartialEq, Eq)]
struct CliArgs {
    command: Command,
    dir: PathBuf,
    strict: bool,
    strict_satori: bool,
}

fn parse_args<I: IntoIterator<Item = String>>(iter: I) -> Result<Option<CliArgs>, String> {
    let args: Vec<String> = iter.into_iter().collect();
    if args.is_empty() {
        return Err("missing subcommand (expected `vacuity`, `axioms`, or `all`)".to_string());
    }

    match args[0].as_str() {
        "-h" | "--help" => {
            print_usage();
            return Ok(None);
        }
        "-V" | "--version" => {
            println!("hanzo-proof-check {}", env!("CARGO_PKG_VERSION"));
            return Ok(None);
        }
        _ => {}
    }

    let command = match args[0].as_str() {
        "vacuity" => Command::Vacuity,
        "axioms" => Command::Axioms,
        "all" => Command::All,
        other => {
            return Err(format!(
                "unknown subcommand `{other}` (expected `vacuity`, `axioms`, or `all`)"
            ))
        }
    };

    let mut dir: Option<PathBuf> = None;
    let mut strict = false;
    let mut strict_satori = false;

    for arg in &args[1..] {
        match arg.as_str() {
            "--strict" => strict = true,
            "--strict-satori" => {
                strict = true;
                strict_satori = true;
            }
            "-h" | "--help" => {
                print_usage();
                return Ok(None);
            }
            s if s.starts_with('-') => {
                return Err(format!("unknown flag `{s}`"));
            }
            path => {
                if dir.is_some() {
                    return Err(format!("unexpected extra positional argument `{path}`"));
                }
                dir = Some(PathBuf::from(path));
            }
        }
    }

    Ok(Some(CliArgs {
        command,
        dir: dir.unwrap_or_else(|| PathBuf::from(".")),
        strict,
        strict_satori,
    }))
}

fn main() -> ExitCode {
    let parsed = match parse_args(env::args().skip(1)) {
        Ok(Some(cli)) => cli,
        Ok(None) => return ExitCode::SUCCESS,
        Err(msg) => {
            eprintln!("error: {msg}\n");
            print_usage();
            return ExitCode::from(2);
        }
    };

    if !parsed.dir.is_dir() {
        eprintln!(
            "error: target directory does not exist: {}",
            parsed.dir.display()
        );
        return ExitCode::from(2);
    }

    let policy = if parsed.strict_satori {
        axioms::AxiomPolicy::StrictSatori
    } else {
        axioms::AxiomPolicy::Foundation
    };

    let code = match parsed.command {
        Command::Vacuity => match vacuity::run_vacuity(&parsed.dir, parsed.strict) {
            Ok(c) => c,
            Err(e) => {
                eprintln!("error: vacuity check failed: {e}");
                1
            }
        },
        Command::Axioms => match axioms::run_axioms_with_policy(&parsed.dir, parsed.strict, policy) {
            Ok(c) => c,
            Err(e) => {
                eprintln!("error: axiom check failed: {e}");
                1
            }
        },
        Command::All => {
            println!("=== [1/2] Vacuity & Open-Goal Audit ===");
            let vac_code = match vacuity::run_vacuity(&parsed.dir, parsed.strict) {
                Ok(c) => c,
                Err(e) => {
                    eprintln!("error: vacuity check failed: {e}");
                    1
                }
            };
            println!("\n=== [2/2] Kernel Axiom Dependency Audit ===");
            let ax_code =
                match axioms::run_axioms_with_policy(&parsed.dir, parsed.strict, policy) {
                    Ok(c) => c,
                    Err(e) => {
                        eprintln!("error: axiom check failed: {e}");
                        1
                    }
                };
            if vac_code != 0 || ax_code != 0 {
                1
            } else {
                0
            }
        }
    };

    ExitCode::from(code as u8)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cli_parses_subcommands_and_strict_flag() {
        let cli = parse_args(["vacuity", "../../lean", "--strict"].map(String::from))
            .unwrap()
            .unwrap();
        assert_eq!(cli.command, Command::Vacuity);
        assert_eq!(cli.dir, PathBuf::from("../../lean"));
        assert!(cli.strict);

        let cli2 = parse_args(["all", "--strict", "lean"].map(String::from))
            .unwrap()
            .unwrap();
        assert_eq!(cli2.command, Command::All);
        assert_eq!(cli2.dir, PathBuf::from("lean"));
        assert!(cli2.strict);

        let cli3 = parse_args(["axioms"].map(String::from)).unwrap().unwrap();
        assert_eq!(cli3.command, Command::Axioms);
        assert_eq!(cli3.dir, PathBuf::from("."));
        assert!(!cli3.strict);
        assert!(!cli3.strict_satori);

        let cli4 = parse_args(["axioms", "lean", "--strict-satori"].map(String::from))
            .unwrap()
            .unwrap();
        assert_eq!(cli4.command, Command::Axioms);
        assert_eq!(cli4.dir, PathBuf::from("lean"));
        assert!(cli4.strict);
        assert!(cli4.strict_satori);

        assert!(parse_args(["unknown"].map(String::from)).is_err());
    }
}
