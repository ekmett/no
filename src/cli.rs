//! Parse the whole invocation before opening files. Each operation owns
//! its modifiers. Unconsumed options are errors, regardless of their order.
use crate::{air, decoder, discovery, synth};
use std::collections::{BTreeSet, HashMap};

pub struct Request {
    pub path: String,
    pub steps: Option<usize>,
    pub action: Action,
}

pub enum Action {
    Unique(Option<String>),
    Short(discovery::Export),
    Lf(LfExport, String),
    Publish(String),
    Arithmetic(usize, air::Mode),
    Program {
        output: Output,
        jit: bool,
        depth: Option<synth::Depth>,
    },
}

pub enum LfExport {
    Core,
    Coverage,
    OutputCoverage,
    Schedule,
}

#[derive(Clone, Copy)]
pub enum ProofFormat {
    Text,
    Graph,
}

pub enum Output {
    Normal,
    Witness,
    Proof(ProofFormat),
    Certify(String),
    Anf,
    JitProof,
    Decode {
        walk: decoder::Walk,
        proof: Option<ProofFormat>,
    },
}

fn program(output: Output) -> Action {
    Action::Program {
        output,
        jit: true,
        depth: None,
    }
}

fn select<'a, T>(slot: &mut Option<(&'a str, T)>, flag: &'a str, value: T) -> Result<(), String> {
    if let Some((other, _)) = slot {
        if *other == flag {
            return Err(format!("duplicate {flag}"));
        }
        return Err(format!("choose one of {other} and {flag}"));
    }
    *slot = Some((flag, value));
    Ok(())
}

pub fn parse(args: &[String]) -> Result<Request, String> {
    use discovery::Export;
    let mut action = None;
    let mut decoding = None;
    let mut path = None;
    let mut steps = None;
    let mut depth = None;
    let mut cases = None;
    let mut seed = 0;
    let mut weights = HashMap::new();
    let mut modifiers = BTreeSet::new();

    let mut args = args.iter().map(String::as_str);
    while let Some(flag) = args.next() {
        let mut value = || {
            args.next()
                .filter(|s| !s.starts_with("--") && *s != "-h")
                .ok_or_else(|| format!("expected argument for {flag}"))
        };
        let command = match flag {
            "--help" | "-h" | "--lsp" => return Err(format!("{flag} must be used alone")),
            "--steps" => {
                if steps.is_some() {
                    return Err("duplicate --steps".into());
                }
                steps = Some(value()?.parse().map_err(|_| "bad step count")?);
                continue;
            }
            "--synth-depth" | "--no-jit" | "--range" | "--seed" | "--adaptive" | "--mutate"
            | "--cold" | "--trace-draws" | "--cases" | "--weight" => {
                if !modifiers.insert(flag) && flag != "--weight" {
                    return Err(format!("duplicate {flag}"));
                }
                match flag {
                    "--synth-depth" => depth = Some(synth::Depth::parse(value()?)?),
                    "--cases" => cases = Some(value()?.to_owned()),
                    "--seed" => seed = value()?.parse().map_err(|_| "expected unsigned seed")?,
                    "--weight" => {
                        let (name, raw) = value()?.split_once('=').ok_or("expected NAME=WEIGHT")?;
                        let w = raw
                            .parse::<u32>()
                            .ok()
                            .filter(|&w| w > 0)
                            .ok_or("expected positive 32-bit weight")?;
                        if name.is_empty() || weights.insert(name.to_string(), w).is_some() {
                            return Err("expected a distinct weight name".into());
                        }
                    }
                    _ => {}
                }
                continue;
            }
            "--bits" | "--bit-depth" | "--draw" | "--draw-answers" | "--luby" => {
                use decoder::Mode;
                let mode = match flag {
                    "--draw" => Mode::Draw,
                    "--draw-answers" => Mode::Answers,
                    "--bits" => Mode::Address(value()?.into()),
                    "--bit-depth" => Mode::Tree(value()?.parse().map_err(|_| "invalid bit depth")?),
                    _ => Mode::Luby(
                        value()?
                            .parse()
                            .ok()
                            .filter(|&n| n > 0)
                            .ok_or("expected positive Luby draw unit")?,
                    ),
                };
                select(&mut decoding, flag, mode)?;
                continue;
            }
            "--unique" => Action::Unique(None),
            "--verify-unique" => Action::Unique(Some(value()?.into())),
            "--unique-term" => Action::Short(Export::Linear(None)),
            "--verify-unique-term" => Action::Short(Export::Linear(Some(value()?.into()))),
            "--term-air" => Action::Short(Export::Term),
            "--term-witness" => Action::Short(Export::Witness(value()?.into())),
            "--synth-air" => Action::Short(Export::Search),
            "--synth-trace" => Action::Short(Export::Trace),
            "--publish" => Action::Publish(value()?.into()),
            "--core" => Action::Lf(LfExport::Core, value()?.into()),
            "--schedule" => Action::Lf(LfExport::Schedule, value()?.into()),
            "--coverage" => Action::Lf(LfExport::Coverage, value()?.into()),
            "--output-coverage" => Action::Lf(LfExport::OutputCoverage, value()?.into()),
            "--air" | "--air-witness" | "--separator" => {
                let bits = value()?.parse().map_err(|_| "invalid AIR bit width")?;
                let mode = match flag {
                    "--air" => air::Mode::Statement,
                    "--air-witness" => air::Mode::Witness,
                    _ => air::Mode::Separator {
                        arg: match value()? {
                            "auto" => None,
                            s => Some(
                                s.parse::<usize>()
                                    .ok()
                                    .and_then(|n| n.checked_sub(1))
                                    .ok_or("expected auto or a one-based separator argument")?,
                            ),
                        },
                        case_file: None,
                        cold: false,
                    },
                };
                Action::Arithmetic(bits, mode)
            }
            "--proof" => program(Output::Proof(ProofFormat::Text)),
            "--proof-graph" => program(Output::Proof(ProofFormat::Graph)),
            "--certify" => program(Output::Certify(value()?.into())),
            "--witness" => program(Output::Witness),
            "--anf" => program(Output::Anf),
            "--jit-proof" => program(Output::JitProof),
            s if s.starts_with("--") => return Err(format!("unknown option {flag}")),
            _ if path.is_none() => {
                path = Some(flag.to_owned());
                continue;
            }
            _ => return Err("use one source file".into()),
        };
        select(&mut action, flag, command)?;
    }

    let (mut name, mut action) = action.unwrap_or(("a plain run", program(Output::Normal)));
    if let Some((flag, mode)) = decoding {
        let proof = match action {
            Action::Program {
                output: Output::Normal,
                ..
            } => None,
            Action::Program {
                output: Output::Proof(format),
                ..
            } => Some(format),
            _ => return Err(format!("choose one of {name} and {flag}")),
        };
        let sampling = !matches!(mode, decoder::Mode::Address(_));
        if sampling {
            modifiers.remove("--seed");
        }
        let range = modifiers.remove("--range");
        modifiers.remove("--weight");
        let walk = decoder::Walk {
            mode,
            finite: range || !weights.is_empty() || sampling,
            weights,
            seed,
            cold: sampling && modifiers.remove("--cold"),
            log: sampling && modifiers.remove("--trace-draws"),
            adaptive: sampling && modifiers.remove("--adaptive"),
            mutate: sampling && modifiers.remove("--mutate"),
        };
        action = program(Output::Decode { walk, proof });
        name = flag;
    }

    match &mut action {
        Action::Arithmetic(
            _,
            air::Mode::Separator {
                case_file, cold, ..
            },
        ) if cases.is_some() => {
            modifiers.remove("--cases");
            *case_file = cases;
            *cold = modifiers.remove("--cold");
        }
        Action::Program {
            output,
            jit,
            depth: selected,
        } => {
            if !matches!(output, Output::JitProof) {
                *jit = !modifiers.remove("--no-jit");
            }
            let synthesis = match output {
                Output::Normal | Output::Proof(_) => true,
                Output::Decode { walk, .. } => !matches!(walk.mode, decoder::Mode::Answers),
                _ => false,
            };
            if synthesis && modifiers.remove("--synth-depth") {
                *selected = depth;
            }
        }
        Action::Unique(Some(_)) if steps.is_some() => {
            return Err("--steps does not apply to --verify-unique".into());
        }
        _ => {}
    }
    if let Some(flag) = modifiers.first() {
        return Err(format!("{flag} does not apply to {name}"));
    }
    Ok(Request {
        path: path.ok_or("expected a source file (try no --help)")?,
        steps,
        action,
    })
}
