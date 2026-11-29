#[derive(Clone, Debug)]
pub enum Sort {
    Prop,
    Type(u32),
}

#[derive(Clone, Debug)]
pub struct Binder {
    pub name: Option<String>,
    pub ty: Option<Expr>,
    pub implicit: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Pow,
}

impl BinOp {
    pub fn const_name(self) -> &'static str {
        match self {
            BinOp::Add => "Nat.add",
            BinOp::Sub => "Nat.sub",
            BinOp::Mul => "Nat.mul",
            BinOp::Div => "Nat.div",
            BinOp::Pow => "Nat.pow",
        }
    }
}

#[derive(Clone, Debug)]
pub struct RwRule {
    pub expr: Expr,
    pub reverse: bool,
}

#[derive(Clone, Debug)]
pub enum Tactic {
    Rfl,
    Exact(Box<Expr>),
    Assumption,
    /// `apply e`: fill the explicit arguments of `e` with holes and check
    /// the result against the goal.
    Apply(Box<Expr>),
    /// `intro h`: introduce a binder of the goal's function type.
    Intro(String),
    /// `have h : T := proof`: add a local proof to the context.
    Have {
        name: String,
        ty: Box<Expr>,
        body: Box<Expr>,
    },
    /// `induction x with | ctor binders => tactics ...`: structural
    /// induction / case analysis, compiled to the type's recursor.
    Induction {
        scrutinee: Box<Expr>,
        cases: Vec<IndCase>,
    },
    /// `calc { a = b := proof, b = c := proof ... }`: a chain of equations,
    /// combined with Eq.trans.
    Calc(Vec<CalcStep>),
    Rw(Vec<RwRule>),
    /// `simp [h1, h2, ...]`: rewrite with the rules repeatedly until no rule
    /// makes progress, then try to close the goal with `rfl`.
    Simp(Vec<RwRule>),
    /// Normalize a Nat polynomial equality using the prelude's semiring laws.
    Ring,
    /// Close equalities whose Nat arithmetic computes to the same numeral.
    NormNum,
    Symm,
}

/// One step of a `calc` chain: `lhs = rhs := proof`.
#[derive(Clone, Debug)]
pub struct CalcStep {
    pub lhs: Expr,
    pub rhs: Expr,
    pub proof: Expr,
}

/// One branch of an `induction` / `cases` tactic.
#[derive(Clone, Debug)]
pub struct IndCase {
    /// Name of the constructor this case handles.
    pub ctor: String,
    /// Names bound to the constructor arguments (and the induction
    /// hypothesis, for a recursive constructor).
    pub binders: Vec<String>,
    pub tactics: Vec<Tactic>,
}

#[derive(Clone, Debug)]
pub struct MatchArm {
    /// The constructors this arm matches; several alternatives share a body.
    pub ctors: Vec<(String, Vec<String>)>,
    pub body: Expr,
}

#[derive(Clone, Debug)]
pub enum Expr {
    Var(String),
    Sort(Sort),
    Lit(u64),
    App(Box<Expr>, Box<Expr>),
    Lam(Vec<Binder>, Box<Expr>),
    Pi(Vec<Binder>, Box<Expr>),
    Arrow(Box<Expr>, Box<Expr>),
    Eq(Box<Expr>, Box<Expr>),
    BinOp(BinOp, Box<Expr>, Box<Expr>),
    Let {
        name: Option<String>,
        ty: Option<Box<Expr>>,
        value: Box<Expr>,
        body: Box<Expr>,
    },
    By(Vec<Tactic>),
    /// `if c then a else b`, where `c` is a `Bool`.
    If(Box<Expr>, Box<Expr>, Box<Expr>),
    Match {
        scrutinee: Box<Expr>,
        arms: Vec<MatchArm>,
    },
    Hole,
}

#[derive(Clone, Debug)]
pub enum Command {
    Def {
        name: String,
        binders: Vec<Binder>,
        ty: Option<Expr>,
        body: Expr,
    },
    Theorem {
        name: String,
        binders: Vec<Binder>,
        ty: Expr,
        body: Expr,
    },
    Example {
        binders: Vec<Binder>,
        ty: Expr,
        body: Expr,
    },
    Axiom {
        name: String,
        binders: Vec<Binder>,
        ty: Expr,
    },
    /// `instance Name : Class := value`: a registered instance of a class.
    Instance {
        name: String,
        ty: Expr,
        body: Expr,
    },
    /// `opaque Name : type := value`: a declaration whose value is computed
    /// once and never unfolded again.
    Opaque {
        name: String,
        ty: Expr,
        body: Expr,
    },
    Check(Expr),
    Eval(Expr),
    Section(Option<String>),
    End(Option<String>),
    Variable(Vec<Binder>),
    Structure {
        name: String,
        params: Vec<Binder>,
        fields: Vec<(String, Expr)>,
    },
    Inductive {
        name: String,
        params: Vec<Binder>,
        ctors: Vec<(String, Expr)>,
    },
}
