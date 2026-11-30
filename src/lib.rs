pub mod ast;
pub mod core;
pub mod elab;
pub mod error;
pub mod lexer;
pub mod parser;
pub mod pretty;

use std::path::Path;

use ast::{Binder, Command};
use core::Global;
use elab::{elab_axiom_type, elab_definition, elab_inductive, elab_structure, elab_theorem, Elab};
use error::{Error, Result};
use pretty::pp_value;

const PRELUDE: &str = include_str!("prelude.lean");

/// Run a complete source file, returning any `#check` / `#eval` output lines.
pub fn run_source(src: &str) -> Result<Vec<String>> {
    let toks = lexer::lex(src)?;
    let cmds = parser::parse(toks)?;
    let mut driver = Driver::new();
    driver.load_prelude()?;
    let mut out = Vec::new();
    for cmd in &cmds {
        if let Some(line) = driver.exec(cmd)? {
            out.push(line);
        }
    }
    Ok(out)
}

/// Run a file from disk.
pub fn run_file(path: impl AsRef<Path>) -> Result<Vec<String>> {
    let src = std::fs::read_to_string(path).map_err(|e| Error::msg(e.to_string()))?;
    run_source(&src)
}

struct Driver {
    g: Global,
    scopes: Vec<Vec<Binder>>,
}

impl Driver {
    fn new() -> Driver {
        Driver {
            g: Global::new(),
            scopes: vec![Vec::new()],
        }
    }

    fn load_prelude(&mut self) -> Result<()> {
        let toks = lexer::lex(PRELUDE)?;
        let cmds = parser::parse(toks)?;
        for cmd in &cmds {
            self.exec(cmd)?;
            // The quotient and Nat.rec constants are declared as axioms; the
            // kernel takes over their reduction as soon as they exist, so
            // later prelude definitions (e.g. `Quot.lift₂`) can compute
            // with them while the prelude is still being loaded.
            self.g.install_quot();
            self.g.install_nat_rec();
            self.g.install_bool_rec();
        }
        Ok(())
    }

    fn active_vars(&self) -> Vec<Binder> {
        self.scopes.iter().flatten().cloned().collect()
    }

    fn active_names(&self) -> Result<Vec<String>> {
        let mut names = Vec::new();
        for scope in &self.scopes {
            for b in scope {
                match &b.name {
                    Some(n) => names.push(n.clone()),
                    None => {
                        return Err(Error::msg("section variables must have names"));
                    }
                }
            }
        }
        Ok(names)
    }

    fn exec(&mut self, cmd: &Command) -> Result<Option<String>> {
        match cmd {
            Command::Variable(binders) => {
                for b in binders {
                    if b.name.is_none() {
                        return Err(Error::msg("section variables must have names"));
                    }
                }
                self.scopes
                    .last_mut()
                    .expect("root scope")
                    .extend(binders.iter().cloned());
                Ok(None)
            }
            Command::Section(_) => {
                self.scopes.push(Vec::new());
                Ok(None)
            }
            Command::End(_) => {
                if self.scopes.len() <= 1 {
                    return Err(Error::msg("`end` without a matching `section`"));
                }
                self.scopes.pop();
                Ok(None)
            }
            Command::Def {
                name,
                binders,
                ty,
                body,
            } => {
                let vars = self.active_vars();
                let auto = self.active_names()?;
                let mut all = vars;
                all.extend_from_slice(binders);
                let (tyterm, bodyterm) =
                    elab_definition(&self.g, Some(name), &all, ty.as_ref(), body)?;
                self.g.add_def(name, tyterm, bodyterm, auto)?;
                Ok(None)
            }
            Command::Theorem {
                name,
                binders,
                ty,
                body,
            } => {
                let vars = self.active_vars();
                let auto = self.active_names()?;
                let mut all = vars;
                all.extend_from_slice(binders);
                let (tyterm, bodyterm) = elab_theorem(&self.g, &all, ty, body)?;
                self.g.add_def(name, tyterm, bodyterm, auto)?;
                Ok(None)
            }
            Command::Example { binders, ty, body } => {
                let vars = self.active_vars();
                let mut all = vars;
                all.extend_from_slice(binders);
                let _ = elab_theorem(&self.g, &all, ty, body)?;
                Ok(None)
            }
            Command::Structure {
                name,
                params,
                fields,
            } => {
                let vars = self.active_vars();
                let auto = self.active_names()?;
                elab_structure(&mut self.g, &vars, &auto, name, params, fields)?;
                Ok(None)
            }
            Command::Inductive {
                name,
                params,
                ctors,
            } => {
                let vars = self.active_vars();
                let auto = self.active_names()?;
                elab_inductive(&mut self.g, &vars, &auto, name, params, ctors)?;
                Ok(None)
            }
            Command::Axiom { name, binders, ty } => {
                let vars = self.active_vars();
                let auto = self.active_names()?;
                let mut all = vars;
                all.extend_from_slice(binders);
                let tyterm = elab_axiom_type(&self.g, &all, ty)?;
                self.g.add_axiom(name, tyterm, auto)?;
                Ok(None)
            }
            Command::Opaque { name, ty, body } => {
                let vars = self.active_vars();
                if !vars.is_empty() {
                    return Err(Error::msg(
                        "`opaque` cannot be declared inside a section with variables",
                    ));
                }
                let (tyterm, bodyterm) = elab_definition(&self.g, None, &[], Some(ty), body)?;
                // The value is computed once, here, and never unfolded again.
                let value = {
                    let el = Elab::new(&self.g);
                    el.eval_term(&bodyterm)
                };
                self.g.add_opaque(name, tyterm, value)?;
                Ok(None)
            }
            Command::Instance { name, ty, body } => {
                let vars = self.active_vars();
                let auto = self.active_names()?;
                let all = vars;
                let (tyterm, bodyterm) = elab_definition(&self.g, None, &all, Some(ty), body)?;
                // The class is the head of the instance's type.
                let class = {
                    let mut el = Elab::new(&self.g);
                    el.push_binders(&all)?;
                    let (tt, _) = el.infer(ty)?;
                    let tyval = el.eval_term(&tt);
                    match &*tyval {
                        crate::core::Value::Induct(id, _) => *id,
                        _ => {
                            return Err(Error::msg(
                                "an instance must have a structure or inductive type",
                            ))
                        }
                    }
                };
                let id = self.g.add_def(name, tyterm, bodyterm, auto)?;
                self.g.instances.push((class, id));
                Ok(None)
            }
            Command::Check(e) => {
                let vars = self.active_vars();
                let ty = {
                    let mut el = Elab::new(&self.g);
                    el.push_binders(&vars)?;
                    let (_, ty) = el.infer(e)?;
                    el.zonk_value(&ty)?
                };
                Ok(Some(pp_value(&self.g, &ty)))
            }
            Command::Eval(e) => {
                let vars = self.active_vars();
                let v = {
                    let mut el = Elab::new(&self.g);
                    el.push_binders(&vars)?;
                    let (t, _) = el.infer(e)?;
                    let t = el.zonk_term(&t)?;
                    el.eval_term(&t)
                };
                Ok(Some(pp_value(&self.g, &v)))
            }
        }
    }
}
