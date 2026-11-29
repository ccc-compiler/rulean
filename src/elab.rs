use std::cmp::Ordering;
use std::rc::Rc;

use crate::ast::*;
use crate::core::*;
use crate::error::{Error, Result};
use crate::pretty::pp_value;

#[derive(Clone)]
pub struct Binding {
    pub name: String,
    pub ty: Val,
    pub value: Option<Val>,
}

struct RewriteInfo {
    alpha: RTerm,
    motive: RTerm,
    source: RTerm,
    target: RTerm,
    eq: RTerm,
    /// The rule's two sides are equal up to a renaming of variables
    /// (commutativity and friends); `simp` only applies such rules when they
    /// decrease the goal in the term order.
    permutative: bool,
}

/// How many instances of a class are tried before giving up.
const MAX_INSTANCE_ATTEMPTS: usize = 8;

/// A recursive definition in progress: the placeholder that stands for the
/// function itself while its body is elaborated, and its parameters.
#[derive(Clone)]
struct RecursiveDef {
    /// The context index of the placeholder.
    var_index: usize,
    /// The context indices of the declared parameters.
    params: Vec<usize>,
}

/// What the `match` compiler needs to replace a recursive call by the
/// induction hypothesis.
struct RecInfo {
    /// The distance from the innermost binder to the placeholder.
    placeholder: u32,
    /// The distance to the induction hypothesis.
    ih: u32,
    /// The distance to the structurally smaller argument.
    smaller: u32,
    /// The position of the structural argument among the parameters.
    position: usize,
    /// How many arguments the function takes.
    arity: usize,
    /// The distance to each parameter.
    params: Vec<u32>,
}

pub struct Elab<'g> {
    pub g: &'g Global,
    pub ctx: Vec<Binding>,
    /// Elaboration-time metavariables, in creation order.
    pub metas: Vec<MetaEntry>,
    /// The universe of the type currently being checked, when known.  It is
    /// used to pick the right recursor when compiling a `match`.
    pub universe: Option<Level>,
    /// The recursive definition being elaborated, if any.
    recursive: Option<RecursiveDef>,
    /// For each class, the instance to try next.  The search starts at this
    /// index, so that a failed elaboration can be retried with the next
    /// instance of the class.
    instance_offsets: std::collections::HashMap<usize, usize>,
    /// The class whose instance search ran last.
    last_instance_class: Option<usize>,
}

pub fn pp_expr(e: &Expr) -> String {
    match e {
        Expr::Var(n) => n.clone(),
        Expr::App(f, x) => format!("{} {}", pp_expr(f), pp_expr(x)),
        Expr::Lit(n) => n.to_string(),
        other => format!("{:?}", other),
    }
}

impl<'g> Elab<'g> {
    pub fn new(g: &'g Global) -> Elab<'g> {
        Elab {
            g,
            ctx: Vec::new(),
            metas: Vec::new(),
            universe: None,
            recursive: None,
            instance_offsets: std::collections::HashMap::new(),
            last_instance_class: None,
        }
    }

    fn env(&self) -> Env {
        let mut env = Env::new();
        for (i, b) in self.ctx.iter().enumerate() {
            let v = match &b.value {
                Some(v) => v.clone(),
                None => Rc::new(Value::Neutral(Neutral::Var(i))),
            };
            env = env.extend(v);
        }
        env
    }

    fn eval(&self, t: &RTerm) -> Val {
        eval(self.g, &self.env(), t)
    }

    pub fn eval_term(&self, t: &RTerm) -> Val {
        self.eval(t)
    }

    /// Resolve the solved metavariables inside a value and re-evaluate it, so
    /// `#check` does not print elaboration holes.
    pub fn zonk_value(&self, v: &Val) -> Result<Val> {
        let d = self.ctx.len();
        let t = quote(self.g, d, v);
        let t = self.zonk(d, &t)?;
        Ok(self.eval(&t))
    }

    fn push(&mut self, name: Option<String>, ty: Val, value: Option<Val>) {
        let name = name.unwrap_or_else(|| format!("#{}", self.ctx.len()));
        self.ctx.push(Binding { name, ty, value });
    }

    fn pop_to(&mut self, n: usize) {
        self.ctx.truncate(n);
    }

    fn lookup(&self, name: &str) -> Option<(u32, Val, Option<Val>)> {
        for (i, b) in self.ctx.iter().enumerate().rev() {
            if b.name == name {
                return Some((
                    (self.ctx.len() - 1 - i) as u32,
                    b.ty.clone(),
                    b.value.clone(),
                ));
            }
        }
        None
    }

    fn conv(&mut self, a: &Val, b: &Val) -> bool {
        let mut c = ConvCtx {
            next: self.ctx.len(),
            metas: Some(&mut self.metas),
            skip: 0,
            snapshot: Vec::new(),
        };
        conv(self.g, &mut c, a, b)
    }

    /// Create a fresh metavariable.
    fn new_meta(&mut self, ty: Option<Val>) -> (RTerm, Val) {
        let id = self.metas.len();
        self.metas.push(MetaEntry::new(ty, self.ctx.len()));
        (t_meta(id), Rc::new(Value::Meta(id)))
    }

    /// Instantiate every solved metavariable in a top-level term (used by
    /// `#check` / `#eval`, which must not leak elaboration metavariables).
    pub fn zonk_term(&self, t: &RTerm) -> Result<RTerm> {
        self.zonk(0, t)
    }

    /// Instantiate every solved metavariable in `t`.  Unsolved metavariables
    /// are an error: the term is about to be stored in the environment.
    fn zonk(&self, depth: usize, t: &RTerm) -> Result<RTerm> {
        match &**t {
            Term::Sort(l) => Ok(t_sort(*l)),
            Term::Var(i) => Ok(t_var(*i)),
            Term::Pi(a, b, imp) => {
                let a = self.zonk(depth, a)?;
                let b = self.zonk(depth + 1, b)?;
                Ok(if *imp { t_pi_impl(a, b) } else { t_pi(a, b) })
            }
            Term::Lam(b) => Ok(t_lam(self.zonk(depth + 1, b)?)),
            Term::App(f, x) => Ok(t_app(self.zonk(depth, f)?, self.zonk(depth, x)?)),
            Term::Let(v, b) => Ok(t_let(self.zonk(depth, v)?, self.zonk(depth + 1, b)?)),
            Term::Const(c) => Ok(t_const(*c)),
            Term::Lit(n) => Ok(t_lit(*n)),
            Term::Meta(i) => {
                let entry = &self.metas[*i];
                match &entry.solution {
                    Some(v) => {
                        // The solution lives in the context the
                        // metavariable was created in; re-index it for the
                        // binders we are under.
                        let home = entry.ctx_len as u32;
                        let quoted = quote(self.g, entry.ctx_len, v);
                        let d = depth as u32;
                        if d < home {
                            return Err(Error::msg("ill-scoped metavariable solution"));
                        }
                        let lifted = lift(&quoted, d - home, 0);
                        // The solution may itself mention other
                        // metavariables, so keep zonking.
                        self.zonk(depth, &lifted)
                    }
                    None => Err(Error::msg(format!(
                        "cannot infer implicit argument ?m{}",
                        i
                    ))),
                }
            }
        }
    }

    fn const_type(&self, id: usize) -> Val {
        self.g.const_type(id)
    }

    /// Instantiate a constant, automatically applying any section variables
    /// that are currently in scope.  This is what makes lemmas declared inside
    /// a `section ... end` usable without repeating the section parameters.
    fn instantiate_constant(&mut self, id: usize) -> Result<(RTerm, Val)> {
        let auto = self.g.consts[id].auto_vars.clone();
        let mut term = t_const(id);
        let mut ty = self.const_type(id);
        for var in auto {
            let Some((idx, local_ty, _)) = self.lookup(&var) else {
                break;
            };
            let (dom, clo) = match &*ty {
                Value::Pi(d, c, _) => (d.clone(), c.clone()),
                _ => break,
            };
            if !self.conv(&local_ty, &dom) {
                break;
            }
            let arg = t_var(idx);
            let av = self.eval(&arg);
            ty = apply_closure(self.g, &clo, av);
            term = t_app(term, arg);
        }
        Ok((term, ty))
    }

    /// Push surface binders into the local context. Used by `#check` and
    /// `#eval` inside a section.
    pub fn push_binders(&mut self, binders: &[Binder]) -> Result<()> {
        for b in binders {
            let tyexpr =
                b.ty.as_ref()
                    .ok_or_else(|| Error::msg("variable requires a type annotation"))?;
            let (tt, tty) = self.infer(tyexpr)?;
            sort_level(&tty).ok_or_else(|| Error::msg("variable type annotation is not a type"))?;
            let dv = self.eval(&tt);
            self.push(b.name.clone(), dv, None);
        }
        Ok(())
    }

    pub fn infer(&mut self, e: &Expr) -> Result<(RTerm, Val)> {
        match e {
            Expr::Var(name) => {
                if let Some((idx, ty, _)) = self.lookup(name) {
                    return Ok((t_var(idx), ty));
                }
                if let Some(&id) = self.g.names.get(name) {
                    return self.instantiate_constant(id);
                }
                if let Some(res) = self.resolve_projection(name)? {
                    return Ok(res);
                }
                Err(Error::msg(format!("unknown identifier `{}`", name)))
            }
            Expr::Sort(s) => {
                let l = match s {
                    Sort::Prop => 0,
                    Sort::Type(n) => n + 1,
                };
                Ok((t_sort(l), Rc::new(Value::Sort(l + 1))))
            }
            Expr::Lit(n) => Ok((t_lit(*n), eval(self.g, &Env::new(), &t_const(self.g.nat)))),
            Expr::Eq(a, b) => self.infer_eq(a, b),
            Expr::BinOp(op, a, b) => {
                let f = Expr::Var(op.const_name().to_string());
                let e = Expr::App(Box::new(Expr::App(Box::new(f), a.clone())), b.clone());
                self.infer(&e)
            }
            Expr::App(f, x) => {
                let (tf, tyf) = self.infer(f)?;
                let (tf, tyf) = self.insert_implicits(tf, tyf)?;
                match &*tyf {
                    Value::Pi(dom, clo, _) => {
                        let ax = self.check(x, dom)?;
                        let av = self.eval(&ax);
                        let res = apply_closure(self.g, clo, av);
                        Ok((t_app(tf, ax), res))
                    }
                    _ => Err(Error::msg(format!(
                        "expected a function type, got {}",
                        pp_value(self.g, &tyf)
                    ))),
                }
            }
            Expr::Lam(binders, body) => self.infer_lam(binders, body),
            Expr::Pi(binders, body) => self.infer_pi(binders, body),
            Expr::Arrow(a, b) => {
                let binder = Binder {
                    name: None,
                    ty: Some((**a).clone()),
                    implicit: false,
                };
                self.infer_pi(&[binder], b)
            }
            Expr::Let {
                name,
                ty,
                value,
                body,
            } => self.infer_let(name, ty, value, body),
            Expr::By(ts) => {
                if let [Tactic::Exact(e)] = &ts[..] {
                    self.infer(e)
                } else {
                    Err(Error::msg("cannot infer the type of a tactic proof"))
                }
            }
            Expr::If(cond, then_branch, else_branch) => {
                let (ct, cty) = self.infer(cond)?;
                if !self.conv(
                    &cty,
                    &Rc::new(Value::Neutral(Neutral::Const(self.g.bool_ty, Vec::new()))),
                ) {
                    return Err(Error::msg(format!(
                        "the condition of `if` must be a Bool, but it has type {}",
                        pp_value(self.g, &cty)
                    )));
                }
                let (tt, tty) = self.infer(then_branch)?;
                let et = self.check(else_branch, &tty)?;
                // `Bool.ite c α x y`: the result type comes second.
                let alpha = quote(self.g, self.ctx.len(), &tty);
                let term = t_app(
                    t_app(t_app(t_app(t_const(self.g.bool_ite), ct), alpha), tt),
                    et,
                );
                Ok((term, tty))
            }
            Expr::Match { .. } => Err(Error::msg(
                "cannot infer the type of a `match`; annotate it",
            )),
            Expr::Hole => Ok(self.new_meta(None)),
        }
    }

    /// Resolve dot notation `x.field` for structure projections.
    fn resolve_projection(&mut self, name: &str) -> Result<Option<(RTerm, Val)>> {
        let Some(pos) = name.rfind('.') else {
            return Ok(None);
        };
        let (head, field) = (&name[..pos], &name[pos + 1..]);
        let Some((idx, hty, _)) = self.lookup(head) else {
            return Ok(None);
        };
        let (cid, args) = match &*hty {
            Value::Induct(id, params) => (*id, params.clone()),
            Value::Neutral(n) => match flatten_const(n) {
                Some((c, a)) => (c, a),
                None => return Ok(None),
            },
            _ => return Ok(None),
        };
        let proj_name = format!("{}.{}", self.g.consts[cid].name, field);
        let Some(&pid) = self.g.names.get(&proj_name) else {
            return Ok(None);
        };
        let (pterm, pty) = self.instantiate_constant(pid)?;

        // The explicit parameters of the projection are the trailing arguments
        // of the record type; find how many there are by looking for the
        // record argument itself.
        let mut found = None;
        for k in 0..=args.len() {
            let mut cur = pty.clone();
            let mut ok = true;
            for i in 0..k {
                let Value::Pi(_, clo, _) = &*cur else {
                    ok = false;
                    break;
                };
                let v = args[args.len() - k + i].clone();
                cur = apply_closure(self.g, clo, v);
            }
            if !ok {
                continue;
            }
            if let Value::Pi(dom, _, _) = &*cur {
                if self.conv(dom, &hty) {
                    found = Some(k);
                    break;
                }
            }
        }
        let Some(explicit) = found else {
            return Ok(None);
        };

        let mut term = pterm;
        let mut ty = pty;
        for i in 0..explicit {
            let v = &args[args.len() - explicit + i];
            let t = quote(self.g, self.ctx.len(), v);
            term = t_app(term, t.clone());
            ty = self.apply_pi(&ty, &t)?;
        }
        let head_term = t_var(idx);
        term = t_app(term, head_term.clone());
        ty = self.apply_pi(&ty, &head_term)?;
        Ok(Some((term, ty)))
    }

    /// Fill the leading implicit binders of a function type with fresh
    /// metavariables.
    fn insert_implicits(&mut self, mut term: RTerm, mut ty: Val) -> Result<(RTerm, Val)> {
        // The metavariables standing for the implicit binders seen so far.
        // They are used to make a class obligation's domain flexible: the
        // domain mentions the constant's own parameters, which become
        // metavariables here.
        let mut seen: Vec<Val> = Vec::new();
        while let Value::Pi(dom, clo, true) = &*ty {
            // A class obligation: the domain mentions the constant's own
            // parameters, which become metavariables here, so that the
            // instance can be found by unification.
            let (arg, arg_val, meta_val) = match self.class_instance(dom, &seen)? {
                Some(inst) => (inst.0.clone(), inst.1.clone(), inst.1),
                None => {
                    let (mt, mv) = self.new_meta(Some(dom.clone()));
                    (mt, mv.clone(), mv)
                }
            };
            term = t_app(term, arg);
            ty = apply_closure(self.g, clo, arg_val);
            seen.push(meta_val);
        }
        Ok((term, ty))
    }

    /// If the domain of an implicit binder is a class type with registered
    /// instances, look for an instance of it.
    ///
    /// The domain mentions the constant's own parameters; those are replaced
    /// by the metavariables that stand for them, so that the instance can be
    /// found by unification.
    fn class_instance(&mut self, dom: &Val, seen: &[Val]) -> Result<Option<(RTerm, Val)>> {
        let class = match &**dom {
            Value::Induct(id, _) => *id,
            _ => return Ok(None),
        };
        if !self.g.instances.iter().any(|(c, _)| *c == class) {
            return Ok(None);
        }
        // Replace the parameters by their metavariables: the variable with
        // de Bruijn index `k` refers to the binder `seen.len() - 1 - k` of
        // the type.
        let mut map = std::collections::HashMap::new();
        for k in 0..seen.len() {
            let m = seen[seen.len() - 1 - k].clone();
            map.insert(k, m);
        }
        let flexible = subst_val(dom, &map);
        let Some(inst) = self.synthesize_instance(&flexible)? else {
            return Ok(None);
        };
        Ok(Some(inst))
    }

    /// Move to the next instance of the class that was searched last.
    ///
    /// Returns false when there is no further instance to try.
    fn next_instance(&mut self) -> bool {
        let Some(class) = self.last_instance_class else {
            return false;
        };
        let total = self.g.instances.iter().filter(|(c, _)| *c == class).count();
        let off = self.instance_offsets.entry(class).or_insert(0);
        if *off + 1 >= total {
            return false;
        }
        *off += 1;
        true
    }

    /// Search the instance table for an instance of the class `target`.
    ///
    /// The instance's type is unified with the target, which may assign
    /// metavariables; a failed candidate is rolled back, so the search
    /// backtracks.
    fn synthesize_instance(&mut self, target: &Val) -> Result<Option<(RTerm, Val)>> {
        let class = match &**target {
            Value::Induct(id, _) => *id,
            _ => return Ok(None),
        };
        let candidates: Vec<usize> = self
            .g
            .instances
            .iter()
            .filter(|(c, _)| *c == class)
            .map(|(_, i)| *i)
            .collect();
        self.last_instance_class = Some(class);
        let start = self.instance_offsets.get(&class).copied().unwrap_or(0);
        for inst in candidates.into_iter().skip(start) {
            let snapshot: Vec<Option<Val>> =
                self.metas.iter().map(|m| m.solution.clone()).collect();
            let inst_ty = self.const_type(inst);
            let mut cc = ConvCtx {
                next: 1_000_000_000,
                metas: Some(&mut self.metas),
                skip: 0,
                snapshot: Vec::new(),
            };
            if conv(self.g, &mut cc, &inst_ty, target) {
                let term = t_const(inst);
                let value = self.eval(&term);
                return Ok(Some((term, value)));
            }
            // Backtrack: undo the assignments this candidate made.
            for (i, sol) in snapshot.into_iter().enumerate() {
                self.metas[i].solution = sol;
            }
        }
        Ok(None)
    }

    /// Replace the recursive calls in a branch of a `match` by the induction
    /// hypothesis.
    ///
    /// The `match` must be on one of the recursive definition's parameters,
    /// and the call must be on the branch's structurally smaller argument.
    fn replace_recursive_call(
        &mut self,
        body: &RTerm,
        scrutinee: &RTerm,
        rec_index: Option<usize>,
        branch_start: usize,
    ) -> Result<RTerm> {
        let Some(rec) = self.recursive.clone() else {
            return Ok(body.clone());
        };
        // Does this branch call the function at all?
        let placeholder = (self.ctx.len() - 1 - rec.var_index) as u32;
        if !mentions_var(body, 0, placeholder) {
            return Ok(body.clone());
        }
        // The match must be on one of the function's parameters: the
        // recursive argument has to become structurally smaller.
        let position = rec.params.iter().position(|p| {
            let expected = (branch_start - 1 - p) as u32;
            matches!(&**scrutinee, Term::Var(i) if *i == expected)
        });
        let Some(position) = position else {
            return Err(Error::msg(
                "a recursive call must be inside a `match` on the recursive argument",
            ));
        };
        // The branch must be of a recursive constructor, so that it has an
        // induction hypothesis.
        let Some(rec_index) = rec_index else {
            return Err(Error::msg(
                "a recursive call must be in a branch of a recursive constructor",
            ));
        };
        let smaller_index = branch_start + rec_index;
        // Implicit arguments are metavariables; substitute the ones that are
        // solved, so that the arguments can be compared with the parameters.
        let body = &self.subst_metas(self.ctx.len(), body);
        let params: Vec<u32> = rec
            .params
            .iter()
            .map(|p| (self.ctx.len() - 1 - p) as u32)
            .collect();
        let info = RecInfo {
            placeholder,
            ih: 0,
            smaller: (self.ctx.len() - 1 - smaller_index) as u32,
            position,
            arity: rec.params.len(),
            params,
        };
        replace_recursive(body, 0, &info)
    }

    /// Structural induction on a variable, compiled to the type's recursor.
    ///
    /// The motive abstracts the scrutinee out of the goal; each case proves
    /// the motive applied to the corresponding constructor, with the
    /// constructor's arguments (and, for a recursive constructor, the
    /// induction hypothesis) in scope.
    fn tac_induction(
        &mut self,
        scrutinee: &Expr,
        cases: &[IndCase],
        expected: &Val,
    ) -> Result<RTerm> {
        // The scrutinee must be a variable in the context.
        let Expr::Var(name) = scrutinee else {
            return Err(Error::msg("`induction` target must be a variable"));
        };
        let Some((idx, ty, _)) = self.lookup(name) else {
            return Err(Error::msg(format!("unknown identifier `{}`", name)));
        };
        // The builtin Nat is not an inductive type, but its recursor works
        // the same way; special-case it here.
        let is_nat = matches!(
            (&*ty, self.g.consts.get(self.g.nat).map(|d| &d.kind)),
            (Value::Neutral(Neutral::Const(c, _)), Some(ConstKind::Axiom))
                if *c == self.g.nat
        );
        let (ind_id, params) = match &*ty {
            Value::Induct(id, ps) => (*id, ps.clone()),
            _ if is_nat => (self.g.nat, Vec::new()),
            _ => {
                return Err(Error::msg(format!(
                    "`induction` needs an inductive type, but `{}` has type {}",
                    name,
                    pp_value(self.g, &ty)
                )))
            }
        };
        let type_name = self.g.consts[ind_id].name.clone();
        let level = self.universe.unwrap_or(0);
        let rec_name = match level {
            0 => format!("{}.rec", type_name),
            1 => format!("{}.recType", type_name),
            _ => {
                return Err(Error::msg(format!(
                    "`induction` cannot eliminate into universe level {}",
                    level
                )))
            }
        };
        let Some(&rec_id) = self.g.names.get(&rec_name) else {
            return Err(Error::msg(format!("`{}` has no recursor", rec_name)));
        };
        let ctor_info: Vec<(String, usize, Option<usize>)> = if is_nat {
            vec![
                ("zero".to_string(), 0, None),
                ("succ".to_string(), 1, Some(0)),
            ]
        } else {
            match &self.g.consts[ind_id].kind {
                ConstKind::Inductive(data) => data
                    .ctors
                    .iter()
                    .map(|c| (c.name.clone(), c.arity, c.rec_index))
                    .collect(),
                _ => return Err(Error::msg("malformed inductive type")),
            }
        };

        // The motive abstracts the scrutinee out of the goal.  The abstracted
        // variable sits at level `ctx.len()`, one past the context, so the
        // body is quoted one level deeper and needs no further lifting.
        let scrutinee_val = self.eval(&t_var(idx));
        let mut found = false;
        // The abstraction variable is fresh, one past the context (the same
        // convention as `rewrite_once`), so it becomes the motive's lambda
        // binder.
        let mut cc = ConvCtx::without_metas(1_000_000_000);
        let motive_body = quote_abstract(
            self.g,
            &mut cc,
            self.ctx.len() + 1,
            expected,
            &scrutinee_val,
            self.ctx.len(),
            &mut found,
        );
        let motive_term = t_lam(motive_body);
        let motive_val = self.eval(&motive_term);

        let start = self.ctx.len();
        let mut branches = Vec::new();
        for (ci, (ctor_name, arity, rec_index)) in ctor_info.iter().enumerate() {
            let Some(case) = cases.iter().find(|c| {
                c.ctor == *ctor_name
                    || format!("{}.{}", type_name, c.ctor) == format!("{}.{}", type_name, ctor_name)
                        && c.ctor.rsplit('.').next() == Some(ctor_name.as_str())
            }) else {
                self.pop_to(start);
                return Err(Error::msg(format!(
                    "`induction` needs a case for constructor `{}`",
                    ctor_name
                )));
            };
            let expected_binders = arity + usize::from(rec_index.is_some());
            if case.binders.len() != expected_binders {
                self.pop_to(start);
                return Err(Error::msg(format!(
                    "constructor `{}` expects {} names, but the case binds {}",
                    ctor_name,
                    expected_binders,
                    case.binders.len()
                )));
            }

            // The constructor's argument types, in the current context.  For
            // Nat there are no constructor constants; the successor's single
            // argument is a Nat.
            let doms: Vec<Val> = if is_nat {
                // The successor's argument has type Nat itself.
                vec![Rc::new(Value::Neutral(Neutral::Const(
                    self.g.nat,
                    Vec::new(),
                )))]
            } else {
                let ctor_full = format!("{}.{}", type_name, ctor_name);
                let ctor_id = *self
                    .g
                    .names
                    .get(&ctor_full)
                    .ok_or_else(|| Error::msg("malformed constructor"))?;
                self.ctor_arg_types(ctor_id, &params)?
            };

            let inner = self.ctx.len();
            let mut arg_vals: Vec<Val> = Vec::new();
            // The constructor's arguments, in order.
            for (i, bname) in case.binders.iter().take(*arity).enumerate() {
                let dom = doms[i].clone();
                let v = Rc::new(Value::Neutral(Neutral::Var(self.ctx.len())));
                arg_vals.push(v.clone());
                self.push(Some(bname.clone()), dom, Some(v));
            }
            // Then the induction hypothesis: the motive at the recursive
            // argument.
            if let Some(rec_pos) = rec_index {
                let ih_name = &case.binders[*arity];
                let ih_ty = apply(self.g, motive_val.clone(), arg_vals[*rec_pos].clone());
                self.push(Some(ih_name.clone()), ih_ty, None);
            }
            // The case's goal: the motive at the constructor application.
            // The motive is applied to the constructor application: a
            // canonical constructor value for inductive types, the literal
            // zero resp. the successor application for Nat.
            let ctor_val = if is_nat {
                match ci {
                    0 => Rc::new(Value::Nat(0)),
                    _ => {
                        let succ =
                            Rc::new(Value::Neutral(Neutral::Const(self.g.nat_succ, Vec::new())));
                        apply(
                            self.g,
                            succ,
                            arg_vals.first().cloned().unwrap_or_else(|| {
                                Rc::new(Value::Neutral(Neutral::Var(self.ctx.len())))
                            }),
                        )
                    }
                }
            } else {
                let ctor_full = format!("{}.{}", type_name, ctor_name);
                let ctor_id = *self
                    .g
                    .names
                    .get(&ctor_full)
                    .ok_or_else(|| Error::msg("malformed constructor"))?;
                let mut ctor_args: Vec<Val> = params.clone();
                ctor_args.extend(arg_vals.iter().cloned());
                Rc::new(Value::Ctor(ctor_id, ci, ctor_args))
            };
            let case_goal = apply(self.g, motive_val.clone(), ctor_val);
            let branch_term = self.check_tactics(&case.tactics, &case_goal);
            self.pop_to(inner);
            let branch_term = match branch_term {
                Ok(t) => t,
                Err(e) => {
                    self.pop_to(start);
                    return Err(e.prepend(&format!("in case `{}`:", ctor_name)));
                }
            };
            // The recursor's branch is a function of the constructor's
            // arguments and the induction hypothesis; the proof was elaborated
            // in exactly that context, so wrapping it in the lambdas needs no
            // re-indexing.
            let k = arity + usize::from(rec_index.is_some());
            let mut wrapped = branch_term;
            for _ in 0..k {
                wrapped = t_lam(wrapped);
            }
            branches.push(wrapped);
        }
        self.pop_to(start);

        // `rec params motive br1 .. brk scrutinee`.
        let mut term = t_const(rec_id);
        for p in &params {
            term = t_app(term, quote(self.g, self.ctx.len(), p));
        }
        term = t_app(term, motive_term);
        let _ = is_nat;
        for b in branches {
            term = t_app(term, b);
        }
        term = t_app(term, t_var(idx));
        Ok(term)
    }

    /// Rewrite with the given rules repeatedly (rounds over all rules, each
    /// round applying the first rule that matches) until no rule makes
    /// progress, then close the goal with `rfl`.
    ///
    /// Ordered rewriting: a permutative rule (one whose sides are equal up to
    /// renaming variables, e.g. commutativity) is applied only when the
    /// rewritten goal is strictly smaller in the term order; the same holds
    /// for a rewrite that leaves the goal definitionally unchanged.  This
    /// gives AC rules a canonical orientation and keeps them terminating, so
    /// a step budget is only a last-resort guard against looping
    /// non-permutative rules.
    fn tac_simp(&mut self, rules: &[RwRule], expected: &Val) -> Result<RTerm> {
        const STEP_BUDGET: usize = 1000;
        let mut goal = expected.clone();
        let mut infos: Vec<RewriteInfo> = Vec::new();
        let mut steps = 0usize;
        // The schedule is deterministic, so a goal that repeats means the
        // rule set cycles (e.g. associativity against gated swaps); stop
        // instead of looping until the step budget.
        let mut seen: std::collections::HashSet<u64> = std::collections::HashSet::new();
        seen.insert(hash_val(&goal));
        loop {
            let mut progressed = false;
            for rule in rules {
                steps += 1;
                if steps > STEP_BUDGET {
                    return Err(Error::msg(format!(
                        "`simp` exceeded {} rewrite steps (a rule may be permutative)",
                        STEP_BUDGET
                    )));
                }
                // A permutative rule is tried at every occurrence until one
                // strictly decreases the goal; other rules only get their
                // first occurrence.
                let mut skip = 0usize;
                let outcome = loop {
                    steps += 1;
                    if steps > STEP_BUDGET {
                        return Err(Error::msg(format!(
                            "`simp` exceeded {} rewrite steps (a rule may be permutative)",
                            STEP_BUDGET
                        )));
                    }
                    match self.rewrite_once(rule, &goal, skip) {
                        Err(_) => break None,
                        Ok((new_goal, info)) => {
                            let no_op = conv(
                                self.g,
                                &mut ConvCtx::without_metas(self.ctx.len()),
                                &goal,
                                &new_goal,
                            );
                            if (info.permutative || no_op)
                                && value_order(self.g, &new_goal, &goal) != Ordering::Less
                            {
                                if info.permutative {
                                    skip += 1;
                                    continue;
                                }
                                break None;
                            }
                            break Some((new_goal, info));
                        }
                    }
                };
                if let Some((new_goal, info)) = outcome {
                    if !seen.insert(hash_val(&new_goal)) {
                        continue;
                    }
                    goal = new_goal;
                    infos.push(info);
                    progressed = true;
                    break;
                }
            }
            if !progressed {
                break;
            }
        }
        // Build the proof: the innermost rewrite is applied first, so fold the
        // Eq.rec wrappers from the last info to the first.
        let mut term = self.elab_rfl(&goal)?;
        for info in infos.into_iter().rev() {
            term = t_app(
                t_app(
                    t_app(
                        t_app(
                            t_app(t_app(t_const(self.g.eq_rec), info.alpha), info.motive),
                            info.source,
                        ),
                        info.target,
                    ),
                    term,
                ),
                info.eq,
            );
        }
        Ok(term)
    }

    /// A chain of equations `a = b := p₁, b = c := p₂, ...` proving the goal
    /// `a = z`: the first step's left side must match the goal's left side,
    /// the last step's right side must match the goal's right side, and the
    /// steps are combined with Eq.trans.
    fn tac_calc(&mut self, steps: &[CalcStep], expected: &Val) -> Result<RTerm> {
        let (alpha_, goal_lhs, goal_rhs) = match &**expected {
            Value::Neutral(Neutral::Const(c, args)) if *c == self.g.eq && args.len() == 3 => {
                (args[0].clone(), args[1].clone(), args[2].clone())
            }
            _ => {
                return Err(Error::msg(format!(
                    "`calc` needs an equality goal, got {}",
                    pp_value(self.g, expected)
                )))
            }
        };

        // Elaborate each step: the two sides must have the same type, each
        // step must start where the previous one ended, and the proof must
        // have the step's type.
        let mut proofs: Vec<RTerm> = Vec::new();
        let mut side_vals: Vec<Val> = Vec::new();
        let mut alpha: Option<Val> = None;
        for (i, step) in steps.iter().enumerate() {
            let (lt, lty) = self.infer(&step.lhs)?;
            let (rt, rty) = self.infer(&step.rhs)?;
            if !self.conv(&lty, &rty) {
                return Err(Error::msg(format!(
                    "`calc` step {} sides have different types: {} vs {}",
                    i + 1,
                    pp_value(self.g, &lty),
                    pp_value(self.g, &rty)
                )));
            }
            if i == 0 {
                if !self.conv(&lty, &alpha_) {
                    return Err(Error::msg(format!(
                        "`calc` steps have type {}, but the goal's type is {}",
                        pp_value(self.g, &lty),
                        pp_value(self.g, &alpha_)
                    )));
                }
            } else {
                let lval = self.eval(&lt);
                if !self.conv(&side_vals[2 * i - 1], &lval) {
                    return Err(Error::msg(format!(
                        "`calc` step {} does not start where the previous one ended",
                        i + 1
                    )));
                }
            }
            if alpha.is_none() {
                alpha = Some(lty.clone());
            }
            side_vals.push(self.eval(&lt));
            side_vals.push(self.eval(&rt));
        }
        if !self.conv(&side_vals[side_vals.len() - 1], &goal_rhs) {
            return Err(Error::msg(format!(
                "`calc` chain ends at {} but the goal's right side is {}",
                pp_value(self.g, &side_vals[side_vals.len() - 1]),
                pp_value(self.g, &goal_rhs)
            )));
        }
        // The first step's left side must be the goal's left side.
        if !self.conv(&side_vals[0], &goal_lhs) {
            return Err(Error::msg(format!(
                "`calc` chain starts at {} but the goal's left side is {}",
                pp_value(self.g, &side_vals[0]),
                pp_value(self.g, &goal_lhs)
            )));
        }

        let alpha_val = alpha.expect("calc steps have a type");
        for (i, step) in steps.iter().enumerate() {
            let expected_ty = Rc::new(Value::Neutral(Neutral::Const(
                self.g.eq,
                vec![
                    alpha_val.clone(),
                    side_vals[2 * i].clone(),
                    side_vals[2 * i + 1].clone(),
                ],
            )));
            proofs.push(
                self.check(&step.proof, &expected_ty)
                    .map_err(|e| e.prepend(&format!("in calc step {}:", i + 1)))?,
            );
        }

        // Eq.trans α a b c p₁ (Eq.trans ... pₙ₋₁ pₙ).
        let mut term = proofs[proofs.len() - 1].clone();
        for i in (0..steps.len() - 1).rev() {
            let a = quote(self.g, self.ctx.len(), &alpha_val);
            let b = quote(self.g, self.ctx.len(), &side_vals[2 * i]);
            let c = quote(self.g, self.ctx.len(), &side_vals[2 * i + 1]);
            let d = quote(self.g, self.ctx.len(), &side_vals[side_vals.len() - 1]);
            let trans = t_const(self.g.eq_trans);
            let t1 = t_app(trans, a);
            let t2 = t_app(t1, b);
            let t3 = t_app(t2, c);
            let t4 = t_app(t3, d);
            let t5 = t_app(t4, proofs[i].clone());
            term = t_app(t5, term);
        }
        Ok(term)
    }

    fn apply_pi(&mut self, ty: &Val, arg: &RTerm) -> Result<Val> {
        let Value::Pi(_, clo, _) = &**ty else {
            return Err(Error::msg("expected a function type"));
        };
        let av = self.eval(arg);
        Ok(apply_closure(self.g, clo, av))
    }

    /// Elaborate a pattern match by compiling it to the recursor of the
    /// scrutinee's inductive type.  The motive is the constant motive
    /// `fun _ => expected`, so every arm has to produce the expected type.
    fn check_match(
        &mut self,
        scrutinee: &Expr,
        arms: &[MatchArm],
        expected: &Val,
    ) -> Result<RTerm> {
        let (scrutinee_term, ty) = self.infer(scrutinee)?;
        let (ind_id, params) = match &*ty {
            Value::Induct(id, ps) => (*id, ps.clone()),
            // The builtin Nat is not an inductive type, but its recursor works
            // the same way; special-case it here.
            _ if matches!(
                &*ty,
                Value::Neutral(Neutral::Const(c, _)) if *c == self.g.nat
            ) =>
            {
                (self.g.nat, Vec::new())
            }
            _ => {
                return Err(Error::msg(format!(
                    "`match` needs an inductive type, but the scrutinee has type {}",
                    pp_value(self.g, &ty)
                )))
            }
        };
        let level = self.universe.unwrap_or(1);
        let rec_name = match level {
            0 => format!("{}.rec", self.g.consts[ind_id].name),
            1 => format!("{}.recType", self.g.consts[ind_id].name),
            _ => {
                return Err(Error::msg(format!(
                    "`match` cannot eliminate into universe level {}",
                    level
                )))
            }
        };
        let Some(&rec_id) = self.g.names.get(&rec_name) else {
            return Err(Error::msg(format!("`{}` has no recursor", rec_name)));
        };

        // The constructors of the inductive type.
        let type_name = self.g.consts[ind_id].name.clone();
        // The builtin Nat is not an inductive type, but its recursor works
        // the same way; special-case it here.
        let is_nat =
            ind_id == self.g.nat && matches!(&self.g.consts[self.g.nat].kind, ConstKind::Axiom);
        let ctors: Vec<(String, usize, usize, Option<usize>)> = if is_nat {
            vec![
                ("zero".to_string(), 0, 0, None),
                ("succ".to_string(), 1, 1, Some(0)),
            ]
        } else {
            match &self.g.consts[ind_id].kind {
                ConstKind::Inductive(data) => data
                    .ctors
                    .iter()
                    .enumerate()
                    .map(|(i, c)| (format!("{}.{}", type_name, c.name), i, c.arity, c.rec_index))
                    .collect(),
                _ => return Err(Error::msg("malformed inductive type")),
            }
        };

        let start = self.ctx.len();
        let mut branches: Vec<Option<RTerm>> = vec![None; ctors.len()];
        for arm in arms {
            for (ctor_name, arm_binders) in &arm.ctors {
                let Some((_, index, arity, rec_index)) = ctors.iter().find(|(n, _, _, _)| {
                    n == ctor_name || n.rsplit('.').next() == Some(ctor_name.as_str())
                }) else {
                    self.pop_to(start);
                    return Err(Error::msg(format!(
                        "`match` has no case for constructor `{}`",
                        ctor_name
                    )));
                };
                if branches[*index].is_some() {
                    self.pop_to(start);
                    return Err(Error::msg(format!(
                        "`match` has two cases for constructor `{}`",
                        ctor_name
                    )));
                }
                if arm_binders.len() != *arity {
                    self.pop_to(start);
                    return Err(Error::msg(format!(
                        "constructor `{}` expects {} arguments, but the pattern binds {}",
                        ctor_name,
                        arity,
                        arm_binders.len()
                    )));
                }
                // The types of the constructor arguments.
                let doms = if is_nat {
                    // The successor's single argument has type Nat itself.
                    vec![Rc::new(Value::Neutral(Neutral::Const(
                        self.g.nat,
                        Vec::new(),
                    )))]
                } else {
                    let ctor_id = *self
                        .g
                        .names
                        .get(&ctors[*index].0)
                        .ok_or_else(|| Error::msg("malformed constructor"))?;
                    self.ctor_arg_types(ctor_id, &params)?
                };
                // The branch takes the constructor arguments and, for a recursive
                // constructor, the induction hypothesis (which has the expected
                // type for a constant motive).
                let inner = self.ctx.len();
                for (i, name) in arm_binders.iter().enumerate() {
                    self.push(Some(name.clone()), doms[i].clone(), None);
                }
                let has_ih = rec_index.is_some();
                if has_ih {
                    self.push(Some("ih".to_string()), expected.clone(), None);
                }
                let body_term = self.check(&arm.body, expected);
                // A recursive definition: a call of the function itself is
                // replaced by the induction hypothesis of this branch.
                let body_term = match body_term {
                    Ok(t) => {
                        let t = match self.replace_recursive_call(
                            &t,
                            &scrutinee_term,
                            *rec_index,
                            inner,
                        ) {
                            Ok(t) => t,
                            Err(e) => {
                                self.pop_to(start);
                                return Err(e);
                            }
                        };
                        t
                    }
                    Err(e) => {
                        self.pop_to(start);
                        return Err(e);
                    }
                };
                self.pop_to(inner);
                let mut branch_term = body_term;
                for _ in 0..arm_binders.len() + usize::from(has_ih) {
                    branch_term = t_lam(branch_term);
                }
                branches[*index] = Some(branch_term);
            }
        }
        self.pop_to(start);
        if branches.iter().any(|b| b.is_none()) {
            return Err(Error::msg(
                "`match` needs a case for every constructor of the inductive type",
            ));
        }
        let branches: Vec<RTerm> = branches.into_iter().map(|b| b.unwrap()).collect();

        // The compiled match: `rec params (fun _ => expected) br1 .. brk x`.
        // The quoted expected type lives in the current context; wrapping it
        // in the motive's lambda puts its free variables one binder deeper,
        // so it has to be lifted.
        let quoted_expected = quote(self.g, self.ctx.len(), expected);
        let motive = t_lam(lift(&quoted_expected, 1, 0));
        let mut term = t_const(rec_id);
        for p in &params {
            term = t_app(term, quote(self.g, self.ctx.len(), p));
        }
        term = t_app(term, motive);
        for b in branches {
            term = t_app(term, b);
        }
        term = t_app(term, scrutinee_term);
        Ok(term)
    }

    /// The types of the arguments of a constructor.
    fn ctor_arg_types(&self, ctor_id: usize, params: &[Val]) -> Result<Vec<Val>> {
        let mut cur = self.g.const_type(ctor_id);
        for pv in params {
            let Value::Pi(_, clo, _) = &*cur else {
                return Err(Error::msg("malformed constructor type"));
            };
            cur = apply_closure(self.g, clo, pv.clone());
        }
        let mut doms = Vec::new();
        let mut level = self.ctx.len();
        while let Value::Pi(dom, clo, _) = &*cur {
            doms.push(dom.clone());
            let fresh = Rc::new(Value::Neutral(Neutral::Var(level)));
            level += 1;
            cur = apply_closure(self.g, clo, fresh);
        }
        Ok(doms)
    }

    fn infer_eq(&mut self, a: &Expr, b: &Expr) -> Result<(RTerm, Val)> {
        let (ta, tya) = self.infer(a)?;
        let (tb, tyb) = self.infer(b)?;
        if !self.conv(&tya, &tyb) {
            return Err(Error::msg(format!(
                "equality arguments have different types: {} vs {}",
                pp_value(self.g, &tya),
                pp_value(self.g, &tyb)
            )));
        }
        let alpha = quote(self.g, self.ctx.len(), &tya);
        let term = t_app(t_app(t_app(t_const(self.g.eq), alpha), ta), tb);
        Ok((term, Rc::new(Value::Sort(0))))
    }

    fn infer_pi(&mut self, binders: &[Binder], body: &Expr) -> Result<(RTerm, Val)> {
        let start = self.ctx.len();
        let mut doms: Vec<RTerm> = Vec::new();
        let mut levels: Vec<Level> = Vec::new();

        for b in binders {
            let tyexpr =
                b.ty.as_ref()
                    .ok_or_else(|| Error::msg("binder requires a type annotation"))?;
            let (tt, tty) = self.infer(tyexpr)?;
            let l = sort_level(&tty)
                .ok_or_else(|| Error::msg("binder type annotation is not a type"))?;
            let dv = self.eval(&tt);
            doms.push(tt);
            levels.push(l);
            self.push(b.name.clone(), dv, None);
        }

        let (bt, bty) = self.infer(body)?;
        let lb = sort_level(&bty).ok_or_else(|| Error::msg("expected a type"))?;
        self.pop_to(start);

        let mut term = bt;
        let mut level = lb;
        for i in (0..binders.len()).rev() {
            term = t_pi(doms[i].clone(), term);
            level = if level == 0 { 0 } else { levels[i].max(level) };
        }
        Ok((term, Rc::new(Value::Sort(level))))
    }

    fn infer_lam(&mut self, binders: &[Binder], body: &Expr) -> Result<(RTerm, Val)> {
        let start = self.ctx.len();
        let mut doms: Vec<RTerm> = Vec::new();

        for b in binders {
            let tyexpr =
                b.ty.as_ref()
                    .ok_or_else(|| Error::msg("cannot infer the type of an unannotated lambda"))?;
            let (tt, tty) = self.infer(tyexpr)?;
            sort_level(&tty).ok_or_else(|| Error::msg("lambda binder annotation is not a type"))?;
            let dv = self.eval(&tt);
            doms.push(tt);
            self.push(b.name.clone(), dv, None);
        }

        let (bt, bty) = self.infer(body)?;
        let cod = quote(self.g, self.ctx.len(), &bty);
        self.pop_to(start);

        let mut term = bt;
        let mut tyterm = cod;
        for i in (0..binders.len()).rev() {
            term = t_lam(term);
            tyterm = t_pi(doms[i].clone(), tyterm);
        }
        let tyval = self.eval(&tyterm);
        Ok((term, tyval))
    }

    fn infer_let(
        &mut self,
        name: &Option<String>,
        ty: &Option<Box<Expr>>,
        value: &Expr,
        body: &Expr,
    ) -> Result<(RTerm, Val)> {
        let start = self.ctx.len();
        let (vterm, vty) = match ty {
            Some(t) => {
                let (tt, tty) = self.infer(t)?;
                sort_level(&tty).ok_or_else(|| Error::msg("let type annotation is not a type"))?;
                let tv = self.eval(&tt);
                let vt = self.check(value, &tv)?;
                (vt, tv)
            }
            None => {
                let (vt, vty) = self.infer(value)?;
                (vt, vty)
            }
        };
        let vval = self.eval(&vterm);
        self.push(name.clone(), vty, Some(vval));
        let (bterm, bty) = self.infer(body)?;
        self.pop_to(start);
        Ok((t_let(vterm, bterm), bty))
    }

    pub fn check(&mut self, e: &Expr, expected: &Val) -> Result<RTerm> {
        match e {
            Expr::Lam(binders, body) => self.check_lam(binders, body, expected),
            Expr::Let {
                name,
                ty,
                value,
                body,
            } => self.check_let(name, ty, value, body, expected),
            Expr::Var(name) if name == "rfl" => self.elab_rfl(expected),
            Expr::Hole => {
                let (t, _) = self.new_meta(Some(expected.clone()));
                Ok(t)
            }
            Expr::By(ts) => self.check_tactics(ts, expected),
            Expr::Match { scrutinee, arms } => self.check_match(scrutinee, arms, expected),
            _ => {
                // A class obligation may have been discharged with the wrong
                // instance; try the next one before giving up.
                for _ in 0..MAX_INSTANCE_ATTEMPTS {
                    let (t, ty) = self.infer(e)?;
                    let (t, ty) = self.insert_implicits(t, ty)?;
                    if self.conv(&ty, expected) {
                        return Ok(t);
                    }
                    if !self.next_instance() {
                        break;
                    }
                }
                let (t, ty) = self.infer(e)?;
                let (t, ty) = self.insert_implicits(t, ty)?;
                let _ = t;
                Err(Error::msg(format!(
                    "type mismatch: expected {}, got {}",
                    pp_value(self.g, expected),
                    pp_value(self.g, &ty)
                )))
            }
        }
    }

    fn check_lam(&mut self, binders: &[Binder], body: &Expr, expected: &Val) -> Result<RTerm> {
        let start = self.ctx.len();
        let mut exp = expected.clone();
        let n = binders.len();

        for b in binders {
            let (dom, clo) = match &*exp {
                Value::Pi(d, c, _) => (d.clone(), c.clone()),
                _ => {
                    self.pop_to(start);
                    return Err(Error::msg(format!(
                        "lambda has more arguments than the expected type {}",
                        pp_value(self.g, &exp)
                    )));
                }
            };

            if let Some(tyexpr) = &b.ty {
                let (tt, tty) = self.infer(tyexpr)?;
                sort_level(&tty)
                    .ok_or_else(|| Error::msg("lambda binder annotation is not a type"))?;
                let dv = self.eval(&tt);
                if !self.conv(&dv, &dom) {
                    self.pop_to(start);
                    return Err(Error::msg(format!(
                        "lambda binder type mismatch: expected {}, got {}",
                        pp_value(self.g, &dom),
                        pp_value(self.g, &dv)
                    )));
                }
            }

            self.push(b.name.clone(), dom.clone(), None);
            let lvl = self.ctx.len() - 1;
            let fresh = Rc::new(Value::Neutral(Neutral::Var(lvl)));
            exp = apply_closure(self.g, &clo, fresh);
        }

        let bodyt = self.check(body, &exp)?;
        self.pop_to(start);
        let mut t = bodyt;
        for _ in 0..n {
            t = t_lam(t);
        }
        Ok(t)
    }

    fn check_let(
        &mut self,
        name: &Option<String>,
        ty: &Option<Box<Expr>>,
        value: &Expr,
        body: &Expr,
        expected: &Val,
    ) -> Result<RTerm> {
        let start = self.ctx.len();
        let (vterm, vty) = match ty {
            Some(t) => {
                let (tt, tty) = self.infer(t)?;
                sort_level(&tty).ok_or_else(|| Error::msg("let type annotation is not a type"))?;
                let tv = self.eval(&tt);
                let vt = self.check(value, &tv)?;
                (vt, tv)
            }
            None => {
                let (vt, vty) = self.infer(value)?;
                (vt, vty)
            }
        };
        let vval = self.eval(&vterm);
        self.push(name.clone(), vty, Some(vval));
        let bterm = self.check(body, expected)?;
        self.pop_to(start);
        Ok(t_let(vterm, bterm))
    }

    fn check_tactics(&mut self, ts: &[Tactic], expected: &Val) -> Result<RTerm> {
        let Some(t) = ts.first() else {
            return Err(Error::msg("empty tactic block"));
        };
        let rest = &ts[1..];
        match t {
            Tactic::Rfl => {
                if !rest.is_empty() {
                    return Err(Error::msg("`rfl` closes the goal; remove trailing tactics"));
                }
                self.elab_rfl(expected)
            }
            Tactic::Exact(e) => {
                if !rest.is_empty() {
                    return Err(Error::msg(
                        "`exact` closes the goal; remove trailing tactics",
                    ));
                }
                self.check(e, expected)
            }
            Tactic::Assumption => {
                if !rest.is_empty() {
                    return Err(Error::msg(
                        "`assumption` closes the goal; remove trailing tactics",
                    ));
                }
                let candidates: Vec<(usize, Val)> = self
                    .ctx
                    .iter()
                    .enumerate()
                    .map(|(i, b)| (i, b.ty.clone()))
                    .collect();
                for (i, ty) in candidates.into_iter().rev() {
                    if self.conv(&ty, expected) {
                        let idx = (self.ctx.len() - 1 - i) as u32;
                        return Ok(t_var(idx));
                    }
                }
                Err(Error::msg(format!(
                    "assumption failed: no hypothesis of type {}",
                    pp_value(self.g, expected)
                )))
            }
            Tactic::Apply(e) => {
                if !rest.is_empty() {
                    return Err(Error::msg(
                        "`apply` closes the goal; remove trailing tactics",
                    ));
                }
                // Count the explicit binders of `e`'s type and fill each one
                // with a hole; implicit binders are skipped (they are filled
                // by insertion when the application is elaborated).  The
                // conclusion is then unified with the goal.
                let (_, ty) = self.infer(e)?;
                let mut n = 0usize;
                let mut depth = 0usize;
                let mut cur = ty;
                loop {
                    let next = match &*cur {
                        Value::Pi(_, clo, imp) => Some((clo.clone(), *imp)),
                        _ => None,
                    };
                    let Some((clo, imp)) = next else {
                        break;
                    };
                    let fresh = Rc::new(Value::Neutral(Neutral::Var(self.ctx.len() + depth)));
                    depth += 1;
                    cur = apply_closure(self.g, &clo, fresh);
                    if !imp {
                        n += 1;
                    }
                }
                let mut term = (**e).clone();
                for _ in 0..n {
                    term = Expr::App(Box::new(term), Box::new(Expr::Hole));
                }
                self.check(&term, expected)
            }
            Tactic::Intro(name) => {
                let (dom, clo) = match &**expected {
                    Value::Pi(d, c, _) => (d.clone(), c.clone()),
                    _ => {
                        return Err(Error::msg(format!(
                            "intro failed: goal is not a function type, but {}",
                            pp_value(self.g, expected)
                        )))
                    }
                };
                let start = self.ctx.len();
                self.push(Some(name.clone()), dom, None);
                let fresh = Rc::new(Value::Neutral(Neutral::Var(start)));
                let exp = apply_closure(self.g, &clo, fresh);
                let body = self.check_tactics(rest, &exp);
                self.pop_to(start);
                Ok(t_lam(body?))
            }
            Tactic::Have { name, ty, body } => {
                // Elaborate the annotation and the proof, add the binding to
                // the context, and continue with the remaining tactics.
                let (tt, tty) = self.infer(ty)?;
                sort_level(&tty)
                    .ok_or_else(|| Error::msg("`have` type annotation is not a type"))?;
                let ty_val = self.eval(&tt);
                let bt = self.check(body, &ty_val)?;
                let bv = self.eval(&bt);
                let start = self.ctx.len();
                self.push(Some(name.clone()), ty_val, Some(bv));
                let rest_term = self.check_tactics(rest, expected);
                self.pop_to(start);
                // The proof stays as a let-binding in the term: the
                // metavariables solved inside `rest` may reference it.
                let rest_term = rest_term?;
                Ok(t_let(bt, rest_term))
            }
            Tactic::Induction { scrutinee, cases } => {
                if !rest.is_empty() {
                    return Err(Error::msg(
                        "`induction` closes the goal; remove trailing tactics",
                    ));
                }
                self.tac_induction(scrutinee, cases, expected)
            }
            Tactic::Simp(rules) => {
                if !rest.is_empty() {
                    return Err(Error::msg(
                        "`simp` closes the goal; remove trailing tactics",
                    ));
                }
                self.tac_simp(rules, expected)
            }
            Tactic::Ring => {
                if !rest.is_empty() {
                    return Err(Error::msg(
                        "`ring` closes the goal; remove trailing tactics",
                    ));
                }
                let rules = [
                    "Nat.add_assoc",
                    "Nat.add_comm",
                    "Nat.add_left_comm",
                    "Nat.zero_add",
                    "Nat.add_zero",
                    "Nat.add_succ",
                    "Nat.succ_add",
                    "Nat.mul_assoc",
                    "Nat.mul_comm",
                    "Nat.mul_left_comm",
                    "Nat.zero_mul",
                    "Nat.mul_zero",
                    "Nat.one_mul",
                    "Nat.mul_one",
                    "Nat.mul_succ",
                    "Nat.succ_mul",
                    "Nat.left_distrib",
                    "Nat.right_distrib",
                ]
                .into_iter()
                .map(|name| RwRule {
                    expr: Expr::Var(name.to_string()),
                    reverse: false,
                })
                .collect::<Vec<_>>();
                self.tac_simp(&rules, expected)
            }
            Tactic::NormNum => {
                if !rest.is_empty() {
                    return Err(Error::msg(
                        "`norm_num` closes the goal; remove trailing tactics",
                    ));
                }
                self.elab_rfl(expected)
                    .map_err(|err| Error::msg(format!("norm_num failed: {}", err.msg)))
            }
            Tactic::Calc(steps) => {
                if !rest.is_empty() {
                    return Err(Error::msg(
                        "`calc` closes the goal; remove trailing tactics",
                    ));
                }
                self.tac_calc(steps, expected)
            }
            Tactic::Symm => self.tac_symm(rest, expected),
            Tactic::Rw(rules) => self.tac_rw(rules, rest, expected),
        }
    }

    fn tac_symm(&mut self, rest: &[Tactic], expected: &Val) -> Result<RTerm> {
        let (alpha, a, b) = match &**expected {
            Value::Neutral(Neutral::Const(c, args)) if *c == self.g.eq && args.len() == 3 => {
                (args[0].clone(), args[1].clone(), args[2].clone())
            }
            _ => {
                return Err(Error::msg(format!(
                    "symm failed: goal is not an equality, but {}",
                    pp_value(self.g, expected)
                )))
            }
        };
        let new_expected = Rc::new(Value::Neutral(Neutral::Const(
            self.g.eq,
            vec![alpha.clone(), b.clone(), a.clone()],
        )));
        let p = self.check_tactics(rest, &new_expected)?;
        let d = self.ctx.len();
        let proof = t_app(
            t_app(
                t_app(
                    t_app(t_const(self.g.eq_symm), quote(self.g, d, &alpha)),
                    quote(self.g, d, &b),
                ),
                quote(self.g, d, &a),
            ),
            p,
        );
        Ok(proof)
    }

    fn tac_rw(&mut self, rules: &[RwRule], rest: &[Tactic], expected: &Val) -> Result<RTerm> {
        let Some(rule) = rules.first() else {
            if rest.is_empty() {
                return self.elab_rfl(expected);
            }
            return self.check_tactics(rest, expected);
        };
        let (new_expected, info) = self.rewrite_once(rule, expected, 0)?;
        let p = self.tac_rw(&rules[1..], rest, &new_expected)?;
        let proof = t_app(
            t_app(
                t_app(
                    t_app(
                        t_app(t_app(t_const(self.g.eq_rec), info.alpha), info.motive),
                        info.source,
                    ),
                    info.target,
                ),
                p,
            ),
            info.eq,
        );
        Ok(proof)
    }

    /// Replace every solved metavariable in `t` by its solution, quoted in
    /// the metavariable's home context and re-indexed for `depth`.
    fn subst_metas(&self, depth: usize, t: &RTerm) -> RTerm {
        match &**t {
            Term::Meta(i) => {
                let entry = &self.metas[*i];
                match &entry.solution {
                    Some(sol) => {
                        let quoted = quote(self.g, entry.ctx_len, sol);
                        let home = entry.ctx_len;
                        if depth >= home {
                            lift(&quoted, (depth - home) as u32, 0)
                        } else {
                            quoted
                        }
                    }
                    None => t_meta(*i),
                }
            }
            Term::Sort(l) => t_sort(*l),
            Term::Var(i) => t_var(*i),
            Term::Pi(a, b, imp) => Rc::new(Term::Pi(
                self.subst_metas(depth, a),
                self.subst_metas(depth + 1, b),
                *imp,
            )),
            Term::Lam(b) => t_lam(self.subst_metas(depth + 1, b)),
            Term::App(f, x) => t_app(self.subst_metas(depth, f), self.subst_metas(depth, x)),
            Term::Let(v, b) => t_let(self.subst_metas(depth, v), self.subst_metas(depth + 1, b)),
            Term::Const(c) => t_const(*c),
            Term::Lit(n) => t_lit(*n),
        }
    }

    /// Match the rule against the goal and rewrite the first occurrence that
    /// is not skipped (`skip` occurrences are passed over, each matched with
    /// fresh metavariable assignments).
    fn rewrite_once(
        &mut self,
        rule: &RwRule,
        expected: &Val,
        skip: usize,
    ) -> Result<(Val, RewriteInfo)> {
        let (ht, hty) = self
            .infer(&rule.expr)
            .map_err(|e| e.prepend(&format!("in rewrite rule {}:", pp_expr(&rule.expr))))?;
        let (ht, hty) = self.insert_implicits(ht, hty)?;
        let (alpha, lhs, rhs) = match &*hty {
            Value::Neutral(Neutral::Const(c, args)) if *c == self.g.eq && args.len() == 3 => {
                (args[0].clone(), args[1].clone(), args[2].clone())
            }
            _ => {
                return Err(Error::msg(format!(
                    "rw expects an equality, got {}",
                    pp_value(self.g, &hty)
                )))
            }
        };
        // A left side that is nothing but a metavariable would match the
        // whole goal; such a rule carries no information.
        if matches!(&*lhs, Value::Meta(_)) {
            return Err(Error::msg("rw rule has an unconstrained left-hand side"));
        }
        let permutative = values_are_permutative(self.g, &lhs, &rhs);

        let d = self.ctx.len();
        let (target, replacement, eq) = if rule.reverse {
            // h : lhs = rhs, rewrite rhs to lhs
            (rhs.clone(), lhs.clone(), ht)
        } else {
            // h : lhs = rhs, rewrite lhs to rhs; transport uses Eq.symm h
            let sym = t_app(
                t_app(
                    t_app(
                        t_app(t_const(self.g.eq_symm), quote(self.g, d, &alpha)),
                        quote(self.g, d, &lhs),
                    ),
                    quote(self.g, d, &rhs),
                ),
                ht,
            );
            (lhs.clone(), rhs.clone(), sym)
        };

        let target_level = self.ctx.len();
        let mut found = false;
        // Skipped occurrences must not leave their metavariable assignments
        // behind, so the walk can roll back to this snapshot.
        let snapshot: Vec<Option<Val>> = self.metas.iter().map(|m| m.solution.clone()).collect();
        let mut cc = ConvCtx {
            next: 1_000_000_000,
            metas: Some(&mut self.metas),
            skip,
            snapshot,
        };
        let body = quote_abstract(
            self.g,
            &mut cc,
            self.ctx.len() + 1,
            expected,
            &target,
            target_level,
            &mut found,
        );
        if !found {
            return Err(Error::msg(format!(
                "rw failed: did not find `{}` in the goal",
                pp_value(self.g, &target)
            )));
        }
        // Substitute the metavariable solutions inside the motive body, then
        // apply the motive to the replacement at the term level and evaluate:
        // this keeps the goal free of metavariables, so later computation
        // (e.g. Nat.add on the instantiated arguments) can reduce.
        let zonked_body = self.subst_metas(self.ctx.len() + 1, &body);
        let replacement_term = self.subst_metas(self.ctx.len(), &quote(self.g, d, &replacement));
        let new_goal_term = subst_at(&zonked_body, &replacement_term, 0);
        let new_expected = self.eval(&new_goal_term);
        let motive = t_lam(zonked_body);

        let info = RewriteInfo {
            alpha: self.subst_metas(d, &quote(self.g, d, &alpha)),
            motive,
            source: replacement_term,
            target: self.subst_metas(d, &quote(self.g, d, &target)),
            eq: self.subst_metas(d, &eq),
            permutative,
        };
        Ok((new_expected, info))
    }

    fn elab_rfl(&mut self, expected: &Val) -> Result<RTerm> {
        if let Value::Neutral(Neutral::Const(c, args)) = &**expected {
            if *c == self.g.eq && args.len() == 3 {
                let alpha = &args[0];
                let x = &args[1];
                let y = &args[2];
                let mut cc = ConvCtx {
                    next: self.ctx.len(),
                    metas: Some(&mut self.metas),
                    skip: 0,
                    snapshot: Vec::new(),
                };
                if conv(self.g, &mut cc, x, y) {
                    let depth = self.ctx.len();
                    let at = quote(self.g, depth, alpha);
                    let xt = quote(self.g, depth, x);
                    return Ok(t_app(t_app(t_const(self.g.eq_refl), at), xt));
                }
                return Err(Error::msg(format!(
                    "rfl failed: `{}` is not definitionally equal to `{}`",
                    pp_value(self.g, x),
                    pp_value(self.g, y)
                )));
            }
        }
        Err(Error::msg(format!(
            "rfl failed: goal is not an equality, but {}",
            pp_value(self.g, expected)
        )))
    }
}

// ---------------------------------------------------------------------------
// Command elaboration
// ---------------------------------------------------------------------------

fn wrap_pi(doms: Vec<(RTerm, bool)>, body: RTerm) -> RTerm {
    doms.into_iter().rev().fold(
        body,
        |acc, (d, imp)| {
            if imp {
                t_pi_impl(d, acc)
            } else {
                t_pi(d, acc)
            }
        },
    )
}

fn wrap_lam(n: usize, body: RTerm) -> RTerm {
    (0..n).fold(body, |acc, _| t_lam(acc))
}

fn elab_params(el: &mut Elab<'_>, binders: &[Binder]) -> Result<Vec<(RTerm, bool)>> {
    let mut doms = Vec::new();
    for b in binders {
        let tyexpr =
            b.ty.as_ref()
                .ok_or_else(|| Error::msg("binder requires a type annotation"))?;
        let (tt, tty) = el.infer(tyexpr)?;
        sort_level(&tty).ok_or_else(|| Error::msg("binder type annotation is not a type"))?;
        let dv = el.eval(&tt);
        doms.push((tt, b.implicit));
        el.push(b.name.clone(), dv, None);
    }
    Ok(doms)
}

pub fn elab_definition(
    g: &Global,
    name: Option<&str>,
    binders: &[Binder],
    ty: Option<&Expr>,
    body: &Expr,
) -> Result<(RTerm, RTerm)> {
    let mut el = Elab::new(g);
    let doms = elab_params(&mut el, binders)?;
    let n = binders.len();

    // A definition that mentions itself is recursive: its body is elaborated
    // with a placeholder for the function, and the recursive calls are
    // replaced by induction hypotheses (see `replace_recursive`).
    let recursive = match name {
        Some(name) if mentions_name(body, name) => {
            if ty.is_none() {
                return Err(Error::msg(
                    "a recursive definition needs an explicit type annotation",
                ));
            }
            true
        }
        _ => false,
    };

    let (result_term, body_term) = match ty {
        Some(t) => {
            let (tt, tty) = el.infer(t)?;
            sort_level(&tty).ok_or_else(|| Error::msg("type annotation is not a type"))?;
            let tv = el.eval(&tt);
            // Bind a placeholder for the function itself, so that the
            // recursive calls can be elaborated and later replaced by
            // induction hypotheses.
            let placeholder = if recursive {
                let fn_term = wrap_pi(doms.clone(), tt.clone());
                let fn_ty = el.eval(&fn_term);
                let index = el.ctx.len();
                el.push(Some(name.unwrap().to_string()), fn_ty, None);
                let params = (index - n..index).collect();
                el.recursive = Some(RecursiveDef {
                    var_index: index,
                    params,
                });
                Some(index)
            } else {
                None
            };
            let bt = el.check(body, &tv)?;
            let bt = match placeholder {
                Some(index) => {
                    el.recursive = None;
                    if mentions_var(&bt, 0, 0) {
                        return Err(Error::msg(
                            "a recursive call must be inside a `match` on the recursive argument",
                        ));
                    }
                    el.pop_to(index);
                    // The placeholder's binder is not part of the definition.
                    remove_innermost(&bt, 0)?
                }
                None => bt,
            };
            (tt, bt)
        }
        None => {
            let (bt, bty) = el.infer(body)?;
            let rt = quote(g, el.ctx.len(), &bty);
            (rt, bt)
        }
    };

    let tyterm = el.zonk(0, &wrap_pi(doms, result_term))?;
    let bodyterm = el.zonk(0, &wrap_lam(n, body_term))?;
    validate_term(g, &el.ctx, &tyterm, Some(&bodyterm))?;
    Ok((tyterm, bodyterm))
}

pub fn elab_theorem(
    g: &Global,
    binders: &[Binder],
    ty: &Expr,
    body: &Expr,
) -> Result<(RTerm, RTerm)> {
    let mut el = Elab::new(g);
    let doms = elab_params(&mut el, binders)?;
    let n = binders.len();

    let (tt, tty) = el.infer(ty)?;
    sort_level(&tty).ok_or_else(|| Error::msg("theorem statement is not a type"))?;
    el.universe = sort_level(&tty);
    let tv = el.eval(&tt);
    let bt = el.check(body, &tv)?;

    let tyterm = el.zonk(0, &wrap_pi(doms, tt))?;
    let bodyterm = el.zonk(0, &wrap_lam(n, bt))?;
    validate_term(g, &el.ctx, &tyterm, Some(&bodyterm))?;
    Ok((tyterm, bodyterm))
}

pub fn elab_axiom_type(g: &Global, binders: &[Binder], ty: &Expr) -> Result<RTerm> {
    let mut el = Elab::new(g);
    let doms = elab_params(&mut el, binders)?;
    let (tt, tty) = el.infer(ty)?;
    sort_level(&tty).ok_or_else(|| Error::msg("axiom type is not a type"))?;
    let tyterm = el.zonk(0, &wrap_pi(doms, tt))?;
    validate_term(g, &el.ctx, &tyterm, None)?;
    Ok(tyterm)
}

pub fn check_expr(g: &Global, e: &Expr) -> Result<(RTerm, Val)> {
    let mut el = Elab::new(g);
    el.infer(e)
}

/// Flatten a neutral application into its head constant and arguments.
fn flatten_const(n: &Neutral) -> Option<(usize, Vec<Val>)> {
    match n {
        Neutral::Const(c, args) => Some((*c, args.clone())),
        Neutral::App(f, x) => {
            let (c, mut args) = flatten_const(f)?;
            args.push(x.clone());
            Some((c, args))
        }
        Neutral::Var(_) => None,
    }
}

pub fn elab_structure(
    g: &mut Global,
    section_vars: &[Binder],
    auto_vars: &[String],
    name: &str,
    params: &[Binder],
    fields: &[(String, Expr)],
) -> Result<()> {
    use std::collections::HashSet;

    let mut generated = vec![
        name.to_string(),
        format!("{}.mk", name),
        format!("{}.eta", name),
    ];
    for (f, _) in fields {
        generated.push(format!("{}.{}", name, f));
        generated.push(format!("{}.{}_mk", name, f));
    }
    let mut seen = HashSet::new();
    for n in &generated {
        if !seen.insert(n.clone()) {
            return Err(Error::msg(format!("duplicate generated name `{}`", n)));
        }
        if g.names.contains_key(n) {
            return Err(Error::msg(format!("`{}` has already been declared", n)));
        }
    }

    let all_params: Vec<Binder> = section_vars
        .iter()
        .cloned()
        .chain(params.iter().cloned())
        .collect();
    let explicit_names: Vec<String> = params
        .iter()
        .map(|b| {
            b.name
                .clone()
                .ok_or_else(|| Error::msg("structure parameters must have names"))
        })
        .collect::<Result<_>>()?;
    let explicit_vars: Vec<Expr> = explicit_names.iter().map(|n| mk_var(n)).collect();
    let foo_params = mk_app(mk_var(name), explicit_vars.clone());

    // A structure is an inductive type with a single constructor whose
    // arguments are the fields.
    let ctor_specs: Vec<CtorSpec> = vec![(
        "mk".to_string(),
        fields
            .iter()
            .map(|(fname, fty)| (Some(fname.clone()), fty.clone()))
            .collect(),
    )];
    let decl = declare_inductive_core(g, section_vars, auto_vars, name, params, &ctor_specs)?;

    // The universe of the field types decides which recursor is used.
    let mut field_levels = Vec::new();
    {
        let mut el = Elab::new(g);
        elab_params(&mut el, &all_params)?;
        for (fname, fty) in fields {
            let (tt, tty) = el.infer(fty).map_err(|e| {
                Error::msg(format!(
                    "structure field `{}` is not well-typed: {}",
                    fname, e.msg
                ))
            })?;
            field_levels.push(sort_level(&tty).unwrap_or(1));
            // Later fields may refer to earlier ones.
            let dv = el.eval(&tt);
            el.push(Some(fname.clone()), dv, None);
        }
    }

    // The projections are definitions: `Name.field` is the recursor applied to
    // the matching argument of the constructor.
    for (i, (fname, fty)) in fields.iter().enumerate() {
        let rec = if field_levels[i] == 0 {
            decl.rec_prop
        } else {
            decl.rec_type
        }
        .ok_or_else(|| Error::msg("missing recursor"))?;
        // The type of the field, with the earlier fields replaced by their
        // projections of the record.
        let field_ty_at = |rec_var: &str| -> Expr {
            let mut map: std::collections::HashMap<String, Expr> = std::collections::HashMap::new();
            for (fname, _) in fields.iter().take(i) {
                let mut args = explicit_vars.clone();
                args.push(mk_var(rec_var));
                map.insert(
                    fname.clone(),
                    mk_app(mk_var(&format!("{}.{}", name, fname)), args),
                );
            }
            subst_expr(fty, &map)
        };
        let proj_ty = mk_pi(
            vec![(Some("r".to_string()), foo_params.clone())],
            field_ty_at("r"),
        );
        let motive = mk_lam(
            vec![(Some("x".to_string()), foo_params.clone())],
            field_ty_at("x"),
        );
        let branch = mk_lam(
            fields
                .iter()
                .map(|(n, t)| (Some(n.clone()), t.clone()))
                .collect(),
            mk_var(&fields[i].0),
        );
        let mut rec_args = explicit_vars.clone();
        rec_args.push(motive);
        rec_args.push(branch);
        rec_args.push(mk_var("r"));
        let proj_def = mk_lam(
            vec![(Some("r".to_string()), foo_params.clone())],
            mk_app(mk_var(&g.consts[rec].name.clone()), rec_args),
        );
        let (tyterm, bodyterm) = elab_definition(g, None, &all_params, Some(&proj_ty), &proj_def)?;
        g.add_def(
            &format!("{}.{}", name, fname),
            tyterm,
            bodyterm,
            auto_vars.to_vec(),
        )?;
    }

    // The computation axiom of each field: the projection of the constructor
    // is the field itself.
    let field_binders: Vec<(Option<String>, Expr)> = fields
        .iter()
        .map(|(n, t)| (Some(n.clone()), t.clone()))
        .collect();
    for (i, (fname, _fty)) in fields.iter().enumerate() {
        // `Eq` requires its type argument to live in `Type`, so a Prop-valued
        // field gets no computation axiom (the projection already computes
        // definitionally).
        if field_levels[i] == 0 {
            continue;
        }
        let mut mk_args = explicit_vars.clone();
        for (n, _) in fields.iter() {
            mk_args.push(mk_var(n));
        }
        let mut proj_args = explicit_vars.clone();
        proj_args.push(mk_app(mk_var(&format!("{}.mk", name)), mk_args));
        let eq_lhs = mk_app(mk_var(&format!("{}.{}", name, fname)), proj_args);
        let ax_ty = mk_pi(
            field_binders.clone(),
            Expr::Eq(Box::new(eq_lhs), Box::new(mk_var(&fields[i].0))),
        );
        let tyterm = elab_axiom_type(g, &all_params, &ax_ty)?;
        g.add_axiom(
            &format!("{}.{}_mk", name, fname),
            tyterm,
            auto_vars.to_vec(),
        )?;
    }

    // Eta: a record is determined by its fields.
    {
        let mut mk_args = explicit_vars.clone();
        for (fname, _) in fields.iter() {
            let mut proj_args = explicit_vars.clone();
            proj_args.push(mk_var("r"));
            mk_args.push(mk_app(mk_var(&format!("{}.{}", name, fname)), proj_args));
        }
        let mk_term = mk_app(mk_var(&format!("{}.mk", name)), mk_args);
        let ax_ty = mk_pi(
            vec![(Some("r".to_string()), foo_params.clone())],
            Expr::Eq(Box::new(mk_term), Box::new(mk_var("r"))),
        );
        let tyterm = elab_axiom_type(g, &all_params, &ax_ty)?;
        g.add_axiom(&format!("{}.eta", name), tyterm, auto_vars.to_vec())?;
    }

    Ok(())
}

/// Elaborate an `inductive` declaration into an inductive type.
///
/// Generates the type former, the constructors and two recursors: `Name.rec`
/// (eliminating into `Prop`) and `Name.recType` (eliminating into `Type`).
/// The recursors reduce definitionally when applied to a constructor.
/// A constructor: its name and the telescope of its arguments.
type CtorSpec = (String, Vec<(Option<String>, Expr)>);

fn declare_inductive_core(
    g: &mut Global,
    section_vars: &[Binder],
    auto_vars: &[String],
    name: &str,
    params: &[Binder],
    ctor_specs: &[CtorSpec],
) -> Result<InductDecl> {
    use std::collections::HashSet;

    let mut decl = InductDecl {
        name_id: 0,
        ctor_ids: Vec::new(),
        rec_prop: None,
        rec_type: None,
    };
    let mut ctor_ids: Vec<usize> = Vec::new();
    let mut generated = vec![
        name.to_string(),
        format!("{}.rec", name),
        format!("{}.recType", name),
    ];
    for (c, _) in ctor_specs {
        generated.push(format!("{}.{}", name, c));
    }
    let mut seen = HashSet::new();
    for n in &generated {
        if !seen.insert(n.clone()) {
            return Err(Error::msg(format!("duplicate generated name `{}`", n)));
        }
        if g.names.contains_key(n) {
            return Err(Error::msg(format!("`{}` has already been declared", n)));
        }
    }

    let all_params: Vec<Binder> = section_vars
        .iter()
        .cloned()
        .chain(params.iter().cloned())
        .collect();
    let param_count = all_params.len();
    let explicit_names: Vec<String> = params
        .iter()
        .map(|b| {
            b.name
                .clone()
                .ok_or_else(|| Error::msg("inductive parameters must have names"))
        })
        .collect::<Result<_>>()?;

    // The type former: `(params) -> Type`.
    let param_doms = {
        let mut el = Elab::new(g);
        elab_params(&mut el, &all_params)?
    };
    let name_ty = wrap_pi(
        param_doms
            .clone()
            .into_iter()
            .map(|(d, _)| (d, false))
            .collect(),
        t_sort(1),
    );
    let data = InductiveData {
        params: param_count,
        ctors: Vec::new(),
    };
    let name_id = g.add_const(
        name,
        name_ty,
        ConstKind::Inductive(data.clone()),
        auto_vars.to_vec(),
    )?;

    // `Name params`, written in surface syntax (section variables are applied
    // automatically, so only the explicit parameters appear here).
    let foo_params = mk_app(
        mk_var(name),
        explicit_names.iter().map(|n| mk_var(n)).collect(),
    );

    // Decompose the constructor types and elaborate them.
    struct Ctor {
        name: String,
        binders: Vec<(Option<String>, Expr)>,
        arity: usize,
        rec_index: Option<usize>,
        ty: RTerm,
    }
    let mut ctor_info = Vec::new();
    {
        let mut el = Elab::new(g);
        elab_params(&mut el, &all_params)?;
        for (cname, spec) in ctor_specs {
            let binders = spec;
            // Name the arguments, and find the recursive one.
            let mut named: Vec<(Option<String>, Expr)> = Vec::new();
            let mut rec_index = None;
            for (i, (bname, bty)) in binders.iter().enumerate() {
                let nm = bname.clone().unwrap_or_else(|| format!("a{}", i + 1));
                if is_recursive_arg(bty, name, &explicit_names) {
                    if rec_index.is_some() {
                        return Err(Error::msg(format!(
                            "constructor `{}` has more than one recursive argument",
                            cname
                        )));
                    }
                    rec_index = Some(i);
                }
                named.push((Some(nm), bty.clone()));
            }
            // Elaborate the type of the constructor.
            let surface = mk_pi(
                all_params
                    .iter()
                    .map(|b| (b.name.clone(), b.ty.clone().unwrap_or(Expr::Hole)))
                    .collect(),
                mk_pi(named.clone(), foo_params.clone()),
            );
            let (tt, tty) = el.infer(&surface)?;
            sort_level(&tty).ok_or_else(|| Error::msg("constructor type is not a type"))?;
            ctor_info.push(Ctor {
                name: cname.clone(),
                arity: named.len(),
                rec_index,
                binders: named,
                ty: tt,
            });
        }
    }

    let data = InductiveData {
        params: param_count,
        ctors: ctor_info
            .iter()
            .map(|c| CtorInfo {
                name: c.name.clone(),
                arity: c.arity,
                rec_index: c.rec_index,
            })
            .collect(),
    };

    // The type former now knows its constructors.
    g.consts[name_id].kind = ConstKind::Inductive(data.clone());

    // The constructors.
    for (i, c) in ctor_info.iter().enumerate() {
        let id = g.add_const(
            &format!("{}.{}", name, c.name),
            c.ty.clone(),
            ConstKind::Constructor(data.clone(), i),
            auto_vars.to_vec(),
        )?;
        ctor_ids.push(id);
    }
    decl.name_id = name_id;

    // The recursors: one eliminating into `Prop`, one into `Type`.
    for (suffix, level) in [("rec", 0u32), ("recType", 1u32)] {
        let motive_ty = mk_arrow(
            foo_params.clone(),
            Expr::Sort(if level == 0 {
                Sort::Prop
            } else {
                Sort::Type(0)
            }),
        );
        let mut branches = Vec::new();
        for c in ctor_info.iter() {
            let arg_names: Vec<String> =
                c.binders.iter().map(|(n, _)| n.clone().unwrap()).collect();
            // The constructor applied to the parameters and its arguments.
            let ctor_app = mk_app(
                mk_var(&format!("{}.{}", name, c.name)),
                explicit_names
                    .iter()
                    .map(|n| mk_var(n))
                    .chain(arg_names.iter().map(|n| mk_var(n)))
                    .collect(),
            );
            let bty = match c.rec_index {
                Some(i) => {
                    // The induction hypothesis is the motive applied to the
                    // recursive argument.
                    let ih_ty = mk_app(mk_var("motive"), vec![mk_var(&arg_names[i])]);
                    mk_pi(
                        c.binders.clone(),
                        mk_pi(
                            vec![(Some("ih".to_string()), ih_ty)],
                            mk_app(mk_var("motive"), vec![ctor_app]),
                        ),
                    )
                }
                None => mk_pi(c.binders.clone(), mk_app(mk_var("motive"), vec![ctor_app])),
            };
            branches.push((Some(format!("br{}", branches.len())), bty));
        }
        let rec_ty = mk_pi(
            all_params
                .iter()
                .map(|b| (b.name.clone(), b.ty.clone().unwrap_or(Expr::Hole)))
                .collect(),
            mk_pi(
                vec![(Some("motive".to_string()), motive_ty)],
                mk_pi(
                    branches,
                    mk_pi(
                        vec![(Some("x".to_string()), foo_params.clone())],
                        mk_app(mk_var("motive"), vec![mk_var("x")]),
                    ),
                ),
            ),
        );
        let (rt, rty) = {
            let mut el = Elab::new(g);
            elab_params(&mut el, &all_params)?;
            let (tt, tty) = el.infer(&rec_ty)?;
            sort_level(&tty).ok_or_else(|| Error::msg("recursor type is not a type"))?;
            (tt, tty)
        };
        let _ = rty;
        let rec_id = g.add_const(
            &format!("{}.{}", name, suffix),
            rt,
            ConstKind::Recursor(data.clone(), level),
            auto_vars.to_vec(),
        )?;
        match suffix {
            "rec" => decl.rec_prop = Some(rec_id),
            _ => decl.rec_type = Some(rec_id),
        }
    }
    decl.ctor_ids = ctor_ids;
    Ok(decl)
}

/// The constants generated for an inductive type.
pub struct InductDecl {
    pub name_id: usize,
    pub ctor_ids: Vec<usize>,
    pub rec_prop: Option<usize>,
    pub rec_type: Option<usize>,
}

/// Declare an inductive type from the source-level types of its constructors.
pub fn elab_inductive(
    g: &mut Global,
    section_vars: &[Binder],
    auto_vars: &[String],
    name: &str,
    params: &[Binder],
    ctors: &[(String, Expr)],
) -> Result<()> {
    let explicit_names: Vec<String> = params
        .iter()
        .map(|b| {
            b.name
                .clone()
                .ok_or_else(|| Error::msg("inductive parameters must have names"))
        })
        .collect::<Result<_>>()?;
    let mut specs = Vec::new();
    for (cname, cty) in ctors {
        let (binders, result) = decompose_surface(cty);
        // The result must be the inductive type itself.
        let (head, args) = flatten_app(&result);
        let head_ok = matches!(&head, Expr::Var(v) if v == name);
        let args_ok = args.len() == explicit_names.len()
            && args
                .iter()
                .zip(explicit_names.iter())
                .all(|(a, n)| matches!(a, Expr::Var(v) if v == n));
        if !(head_ok && args_ok) {
            return Err(Error::msg(format!(
                "constructor `{}` must return `{}`",
                cname, name
            )));
        }
        specs.push((cname.clone(), binders));
    }
    declare_inductive_core(g, section_vars, auto_vars, name, params, &specs)?;
    Ok(())
}

/// Flatten a surface application into its head and arguments.
fn mk_var(n: &str) -> Expr {
    Expr::Var(n.to_string())
}

fn mk_app(f: Expr, args: Vec<Expr>) -> Expr {
    args.into_iter()
        .fold(f, |acc, a| Expr::App(Box::new(acc), Box::new(a)))
}

fn mk_pi(binders: Vec<(Option<String>, Expr)>, body: Expr) -> Expr {
    Expr::Pi(
        binders
            .into_iter()
            .map(|(n, t)| Binder {
                name: n,
                ty: Some(t),
                implicit: false,
            })
            .collect(),
        Box::new(body),
    )
}

fn mk_arrow(a: Expr, b: Expr) -> Expr {
    Expr::Arrow(Box::new(a), Box::new(b))
}

fn mk_lam(binders: Vec<(Option<String>, Expr)>, body: Expr) -> Expr {
    Expr::Lam(
        binders
            .into_iter()
            .map(|(n, t)| Binder {
                name: n,
                ty: Some(t),
                implicit: false,
            })
            .collect(),
        Box::new(body),
    )
}

/// Replace the free variables named in `map` by the given expressions.
fn subst_expr(e: &Expr, map: &std::collections::HashMap<String, Expr>) -> Expr {
    match e {
        Expr::Var(n) => map.get(n).cloned().unwrap_or_else(|| e.clone()),
        Expr::App(f, x) => Expr::App(Box::new(subst_expr(f, map)), Box::new(subst_expr(x, map))),
        Expr::Lam(bs, body) => Expr::Lam(bs.clone(), Box::new(subst_expr(body, map))),
        Expr::Pi(bs, body) => Expr::Pi(bs.clone(), Box::new(subst_expr(body, map))),
        Expr::Arrow(a, b) => {
            Expr::Arrow(Box::new(subst_expr(a, map)), Box::new(subst_expr(b, map)))
        }
        Expr::Eq(a, b) => Expr::Eq(Box::new(subst_expr(a, map)), Box::new(subst_expr(b, map))),
        Expr::If(c, t, e) => Expr::If(
            Box::new(subst_expr(c, map)),
            Box::new(subst_expr(t, map)),
            Box::new(subst_expr(e, map)),
        ),
        Expr::BinOp(op, a, b) => Expr::BinOp(
            *op,
            Box::new(subst_expr(a, map)),
            Box::new(subst_expr(b, map)),
        ),
        Expr::Let {
            name,
            ty,
            value,
            body,
        } => Expr::Let {
            name: name.clone(),
            ty: ty.clone().map(|t| Box::new(subst_expr(&t, map))),
            value: Box::new(subst_expr(value, map)),
            body: Box::new(subst_expr(body, map)),
        },
        Expr::By(ts) => Expr::By(ts.clone()),
        Expr::Match { scrutinee, arms } => Expr::Match {
            scrutinee: Box::new(subst_expr(scrutinee, map)),
            arms: arms.clone(),
        },
        Expr::Sort(s) => Expr::Sort(s.clone()),
        Expr::Lit(n) => Expr::Lit(*n),
        Expr::Hole => Expr::Hole,
    }
}

/// Split a surface type into its telescope and its result.
fn decompose_surface(t: &Expr) -> (Vec<(Option<String>, Expr)>, Expr) {
    match t {
        Expr::Arrow(a, b) => {
            let (mut binders, result) = decompose_surface(b);
            let mut out = vec![(None, (**a).clone())];
            out.append(&mut binders);
            (out, result)
        }
        Expr::Pi(binders, body) => {
            let (mut rest, result) = decompose_surface(body);
            let mut out: Vec<(Option<String>, Expr)> = binders
                .iter()
                .map(|b| (b.name.clone(), b.ty.clone().unwrap_or(Expr::Hole)))
                .collect();
            out.append(&mut rest);
            (out, result)
        }
        other => (Vec::new(), other.clone()),
    }
}

fn flatten_app(e: &Expr) -> (Expr, Vec<Expr>) {
    match e {
        Expr::App(f, x) => {
            let (head, mut args) = flatten_app(f);
            args.push((**x).clone());
            (head, args)
        }
        other => (other.clone(), Vec::new()),
    }
}

/// Is the given argument type syntactically `Name params`?
fn is_recursive_arg(ty: &Expr, name: &str, explicit: &[String]) -> bool {
    let (head, args) = flatten_app(ty);
    matches!(&head, Expr::Var(v) if v == name)
        && args.len() == explicit.len()
        && args
            .iter()
            .zip(explicit.iter())
            .all(|(a, n)| matches!(a, Expr::Var(v) if v == n))
}

// ---------------------------------------------------------------------------
// Kernel-term type checking
// ---------------------------------------------------------------------------

/// Pretty-print a kernel term by evaluating it in the given context.
fn pp_term(g: &Global, ctx: &[Binding], t: &RTerm) -> String {
    pp_value(g, &eval(g, &elab_env(ctx), t))
}

/// Check the zonked type (and body, if any) of a declaration before it is
/// stored in the environment.
fn validate_term(
    g: &Global,
    ctx: &[Binding],
    tyterm: &RTerm,
    bodyterm: Option<&RTerm>,
) -> Result<()> {
    let mut check_ctx = ctx.to_vec();
    check_core_term(g, &mut check_ctx, tyterm, None)
        .map_err(|e| e.prepend(&format!("in type {}:", pp_term(g, ctx, tyterm))))?;
    if let Some(bodyterm) = bodyterm {
        let ty_val = eval(g, &elab_env(ctx), tyterm);
        let mut check_ctx = ctx.to_vec();
        check_core_term(g, &mut check_ctx, bodyterm, Some(&ty_val))
            .map_err(|e| e.prepend(&format!("in body {}:", pp_term(g, ctx, bodyterm))))?;
    }
    Ok(())
}

/// Substitute `x` for the innermost variable (de Bruijn index `depth`) of `t`.

/// Type-check a kernel term (with an optional expected type) and return its
/// type.
///
/// This runs on *zonked* terms, right before they are stored in the
/// environment, so a term produced by elaboration (including one whose
/// metavariables were solved by unification) cannot enter the environment
/// unless it really type-checks.
fn check_core_term(
    g: &Global,
    ctx: &mut Vec<Binding>,
    t: &RTerm,
    expected: Option<&Val>,
) -> Result<Val> {
    let ty = match &**t {
        Term::Sort(l) => Rc::new(Value::Sort(l + 1)),
        Term::Lit(_) => eval(g, &Env::new(), &t_const(g.nat)),
        Term::Const(c) => g.const_type(*c),
        Term::Meta(_) => {
            return Err(Error::msg("ill-typed term: unsolved metavariable"));
        }
        Term::Var(i) => {
            let n = ctx.len();
            let i = *i as usize;
            if i >= n {
                return Err(Error::msg(format!(
                    "ill-typed term: de Bruijn index {} out of range",
                    i
                )));
            }
            ctx[n - 1 - i].ty.clone()
        }
        Term::Pi(a, b, _) => {
            let ta = check_core_term(g, ctx, a, None)?;
            let la = sort_level(&ta)
                .ok_or_else(|| Error::msg("ill-typed term: Pi domain is not a type"))?;
            let av = eval(g, &elab_env(ctx), a);
            ctx.push(Binding {
                name: "#".to_string(),
                ty: av,
                value: None,
            });
            let tb = check_core_term(g, ctx, b, None);
            ctx.pop();
            let tb = tb?;
            let lb = sort_level(&tb)
                .ok_or_else(|| Error::msg("ill-typed term: Pi codomain is not a type"))?;
            // Impredicative Prop, matching infer_pi.
            Rc::new(Value::Sort(if lb == 0 { 0 } else { la.max(lb) }))
        }
        Term::Lam(b) => {
            let Some(exp) = expected else {
                return Err(Error::msg(
                    "ill-typed term: lambda without an expected type",
                ));
            };
            let Value::Pi(dom, clo, _) = &**exp else {
                return Err(Error::msg(
                    "ill-typed term: lambda against a non-function type",
                ));
            };
            ctx.push(Binding {
                name: "#".to_string(),
                ty: dom.clone(),
                value: None,
            });
            let fresh = Rc::new(Value::Neutral(Neutral::Var(ctx.len() - 1)));
            let body_ty = apply_closure(g, clo, fresh);
            let r = check_core_term(g, ctx, b, Some(&body_ty));
            ctx.pop();
            r?;
            exp.clone()
        }
        Term::App(f, x) => {
            // A beta-redex is checked after substitution.
            if let Term::Lam(body) = &**f {
                let redex = subst_at(body, x, 0);
                return check_core_term(g, ctx, &redex, expected);
            }
            let tf = check_core_term(g, ctx, f, None)?;
            let Value::Pi(dom, clo, _) = &*tf else {
                return Err(Error::msg("ill-typed term: applying a non-function"));
            };
            check_core_term(g, ctx, x, Some(dom))?;
            let xv = eval(g, &elab_env(ctx), x);
            apply_closure(g, clo, xv)
        }
        Term::Let(v, b) => {
            // A lambda value has no type annotation in the term; check it by
            // zeta-expanding the let.
            if let Term::Lam(_) = &**v {
                let redex = subst_at(b, v, 0);
                return check_core_term(g, ctx, &redex, expected);
            }
            let tv = check_core_term(g, ctx, v, None)?;
            let vv = eval(g, &elab_env(ctx), v);
            ctx.push(Binding {
                name: "#".to_string(),
                ty: tv,
                value: Some(vv),
            });
            let r = check_core_term(g, ctx, b, expected);
            ctx.pop();
            r?
        }
    };
    if let Some(exp) = expected {
        let mut c = ConvCtx::without_metas(ctx.len());
        if !conv(g, &mut c, &ty, exp) {
            return Err(Error::msg(format!(
                "ill-typed term: expected {}, got {}",
                pp_value(g, exp),
                pp_value(g, &ty)
            )));
        }
    }
    Ok(ty)
}

/// The evaluation environment for a context of bindings: binder `i` is the
/// neutral variable at level `i`, unless it has a known value.
fn elab_env(ctx: &[Binding]) -> Env {
    let mut env = Env::new();
    for (i, b) in ctx.iter().enumerate() {
        let v = match &b.value {
            Some(v) => v.clone(),
            None => Rc::new(Value::Neutral(Neutral::Var(i))),
        };
        env = env.extend(v);
    }
    env
}

/// Does the expression mention the given name?  Used to detect a recursive
/// definition.
pub fn mentions_name(e: &Expr, name: &str) -> bool {
    match e {
        Expr::Var(n) => n == name,
        Expr::App(f, x) => mentions_name(f, name) || mentions_name(x, name),
        Expr::Lam(bs, b) => {
            bs.iter()
                .any(|bd| bd.ty.as_ref().is_some_and(|t| mentions_name(t, name)))
                || mentions_name(b, name)
        }
        Expr::Pi(bs, b) => {
            bs.iter()
                .any(|bd| bd.ty.as_ref().is_some_and(|t| mentions_name(t, name)))
                || mentions_name(b, name)
        }
        Expr::Arrow(a, b) => mentions_name(a, name) || mentions_name(b, name),
        Expr::Eq(a, b) => mentions_name(a, name) || mentions_name(b, name),
        Expr::BinOp(_, a, b) => mentions_name(a, name) || mentions_name(b, name),
        Expr::Let {
            ty, value, body, ..
        } => {
            ty.as_ref().is_some_and(|t| mentions_name(t, name))
                || mentions_name(value, name)
                || mentions_name(body, name)
        }
        Expr::By(ts) => ts.iter().any(|t| tactic_mentions(t, name)),
        Expr::If(c, t, e) => {
            mentions_name(c, name) || mentions_name(t, name) || mentions_name(e, name)
        }
        Expr::Match { scrutinee, arms } => {
            mentions_name(scrutinee, name) || arms.iter().any(|a| mentions_name(&a.body, name))
        }
        _ => false,
    }
}

fn tactic_mentions(t: &Tactic, name: &str) -> bool {
    match t {
        Tactic::Exact(e) => mentions_name(e, name),
        Tactic::Apply(e) => mentions_name(e, name),
        Tactic::Have { ty, body, .. } => mentions_name(ty, name) || mentions_name(body, name),
        Tactic::Rw(rules) | Tactic::Simp(rules) => {
            rules.iter().any(|r| mentions_name(&r.expr, name))
        }
        Tactic::Calc(steps) => steps.iter().any(|s| {
            mentions_name(&s.lhs, name)
                || mentions_name(&s.rhs, name)
                || mentions_name(&s.proof, name)
        }),
        Tactic::Induction { scrutinee, cases } => {
            mentions_name(scrutinee, name)
                || cases
                    .iter()
                    .any(|c| c.tactics.iter().any(|t| tactic_mentions(t, name)))
        }
        _ => false,
    }
}

/// Replace the recursive calls of a definition by the induction hypothesis.
///
/// The call must be fully applied and its structural argument must be the
/// branch's smaller argument, so that the recursion is structural.
fn replace_recursive(t: &RTerm, depth: u32, info: &RecInfo) -> Result<RTerm> {
    // Collect the application spine.
    let mut args: Vec<&RTerm> = Vec::new();
    let mut head = t;
    while let Term::App(f, x) = &**head {
        args.push(x);
        head = f;
    }
    args.reverse();
    if let Term::Var(i) = &**head {
        if *i as u32 == info.placeholder + depth {
            if args.len() != info.arity {
                return Err(Error::msg(
                    "a recursive call must be applied to all of the function's arguments",
                ));
            }
            let smaller = &args[info.position];
            match &***smaller {
                Term::Var(j) if *j as u32 == info.smaller + depth => {}
                _ => {
                    return Err(Error::msg(
                        "a recursive call must be on a structurally smaller argument",
                    ))
                }
            }
            // The other arguments must be the function's own parameters: the
            // induction hypothesis only stands for the same function applied
            // to the smaller argument.
            for (j, arg) in args.iter().enumerate() {
                if j == info.position {
                    continue;
                }
                let expected = info.params[j] + depth;
                match &***arg {
                    Term::Var(v) if *v as u32 == expected => {}
                    _ => {
                        return Err(Error::msg(
                            "a recursive call must use the function's own arguments",
                        ))
                    }
                }
            }
            return Ok(t_var(info.ih + depth));
        }
    }
    match &**t {
        Term::Pi(a, b, imp) => Ok(Rc::new(Term::Pi(
            replace_recursive(a, depth, info)?,
            replace_recursive(b, depth + 1, info)?,
            *imp,
        ))),
        Term::Lam(b) => Ok(t_lam(replace_recursive(b, depth + 1, info)?)),
        Term::App(f, x) => Ok(t_app(
            replace_recursive(f, depth, info)?,
            replace_recursive(x, depth, info)?,
        )),
        Term::Let(v, b) => Ok(t_let(
            replace_recursive(v, depth, info)?,
            replace_recursive(b, depth + 1, info)?,
        )),
        _ => Ok(t.clone()),
    }
}

/// Remove the innermost binder of a term, shifting its free variables down
/// by one.  This drops the placeholder that stood for a recursive function.
fn remove_innermost(t: &RTerm, depth: u32) -> Result<RTerm> {
    match &**t {
        Term::Var(i) => {
            if *i < depth {
                Ok(t_var(*i))
            } else if *i == depth {
                Err(Error::msg(
                    "a recursive call must be inside a `match` on the recursive argument",
                ))
            } else {
                Ok(t_var(*i - 1))
            }
        }
        Term::Pi(a, b, imp) => Ok(Rc::new(Term::Pi(
            remove_innermost(a, depth)?,
            remove_innermost(b, depth + 1)?,
            *imp,
        ))),
        Term::Lam(b) => Ok(t_lam(remove_innermost(b, depth + 1)?)),
        Term::App(f, x) => Ok(t_app(
            remove_innermost(f, depth)?,
            remove_innermost(x, depth)?,
        )),
        Term::Let(v, b) => Ok(t_let(
            remove_innermost(v, depth)?,
            remove_innermost(b, depth + 1)?,
        )),
        _ => Ok(t.clone()),
    }
}

/// Does the term refer to the variable at the given distance from the
/// innermost binder?
fn mentions_var(t: &RTerm, depth: u32, distance: u32) -> bool {
    match &**t {
        Term::Var(i) => *i as u32 == distance + depth,
        Term::Pi(a, b, _) => {
            mentions_var(a, depth, distance) || mentions_var(b, depth + 1, distance)
        }
        Term::Lam(b) => mentions_var(b, depth + 1, distance),
        Term::App(f, x) => mentions_var(f, depth, distance) || mentions_var(x, depth, distance),
        Term::Let(v, b) => mentions_var(v, depth, distance) || mentions_var(b, depth + 1, distance),
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Value-level substitution
// ---------------------------------------------------------------------------

/// Replace the free variables of a value: `map` maps de Bruijn indices (in
/// the value's scope) to their replacements.  Indices that are not in the
/// map are left alone.
fn subst_val(v: &Val, map: &std::collections::HashMap<usize, Val>) -> Val {
    match &**v {
        Value::Neutral(Neutral::Var(i)) => match map.get(i) {
            Some(x) => x.clone(),
            None => v.clone(),
        },
        Value::Neutral(Neutral::App(f, x)) => {
            let nf = subst_neutral(f, map);
            let nx = subst_val(x, map);
            Rc::new(Value::Neutral(Neutral::App(Rc::new(nf), nx)))
        }
        Value::Neutral(Neutral::Const(c, args)) => {
            let args: Vec<Val> = args.iter().map(|a| subst_val(a, map)).collect();
            Rc::new(Value::Neutral(Neutral::Const(*c, args)))
        }
        Value::Induct(id, params) => {
            let params: Vec<Val> = params.iter().map(|a| subst_val(a, map)).collect();
            Rc::new(Value::Induct(*id, params))
        }
        Value::Ctor(id, idx, args) => {
            let args: Vec<Val> = args.iter().map(|a| subst_val(a, map)).collect();
            Rc::new(Value::Ctor(*id, *idx, args))
        }
        Value::QuotType(a, r) => Rc::new(Value::QuotType(subst_val(a, map), subst_val(r, map))),
        Value::QuotMk(a, r, x) => Rc::new(Value::QuotMk(
            subst_val(a, map),
            subst_val(r, map),
            subst_val(x, map),
        )),
        _ => v.clone(),
    }
}

fn subst_neutral(n: &Neutral, map: &std::collections::HashMap<usize, Val>) -> Neutral {
    match n {
        Neutral::Var(i) => match map.get(i) {
            Some(x) => match &**x {
                Value::Neutral(Neutral::Var(j)) => Neutral::Var(*j),
                _ => n.clone(),
            },
            None => n.clone(),
        },
        Neutral::App(f, x) => Neutral::App(Rc::new(subst_neutral(f, map)), subst_val(x, map)),
        Neutral::Const(c, args) => {
            Neutral::Const(*c, args.iter().map(|a| subst_val(a, map)).collect())
        }
    }
}
