# rulean

A tiny, fast **Lean-like dependently typed proof engine** written in Rust.

It implements a real (small) kernel, not an interpreter for a toy surface
syntax:

- dependent function types (`(x : A) → B`, `∀ x : A, B`, `A → B`)
- universes `Prop`, `Type`, `Type n`
- `def`, `theorem`, `example`, `axiom`, `opaque` (a value computed once);
  `def` may recurse, with the recursive calls checked to be structurally
  smaller and compiled to the recursor
- lambdas, application, local `let`
- `Nat` literals and arithmetic (`+ - * / ^`, `Nat.succ`, `Nat.beq`)
- equality `a = b` with `rfl`, symmetry (`Eq.symm`), transitivity
  (`Eq.trans`), and rewriting (`rw`, including reverse `rw [← h]`)
- implicit arguments (`{x : T}`) solved by unification, and `_` holes
- a tiny tactic set behind `by`: `rfl`, `exact`, `assumption`, `intro`,
  `rw [h1, h2]`,
  `symm`, `apply`, `have`, `simp` (with ordered rewriting, so permutative
  rules such as commutativity terminate and AC rearrangements close
  automatically), `ring` for Nat semiring polynomial identities, `norm_num`
  for closed Nat arithmetic, `calc` chains, and
  `induction`/`cases` compiled to recursors (including the builtin
  `Nat`)
- `section` / `variable` blocks: declarations inside a section automatically
  take the section variables as parameters, and section lemmas apply those
  variables automatically
- `inductive` declarations with **definitional** recursors (`Name.rec` into
  `Prop`, `Name.recType` into `Type`), so functions can be defined by
  structural recursion
- `structure` declarations (single-constructor inductives): projections are
  definitions, fields may depend on earlier fields, plus dot notation `r.field`
- `match` expressions, compiled to the recursor of the scrutinee's type
- quotient types: `Quot`/`Quot.mk`/`Quot.lift`/`Quot.ind` with definitional
  reduction, plus the `Quot.sound` axiom and the derived binary lift
  `Quot.lift₂`
- a built-in prelude (`src/prelude.lean`) with Church-encoded logic: `And`,
  `Or`, `Not`, `Exists`, `Iff`, `True`, `False`, `Ne`, a `classical` axiom,
  the derived Nat arithmetic laws (`Nat.add_comm` and friends), and the
  derived no-confusion facts (`Nat.succ_ne_zero`, `Nat.succ_inj`)
- typeclasses: a class is a structure, an `instance` is a registered constant,
  and an implicit argument whose type is a class is an obligation that the
  elaborator discharges by searching the instance table (with backtracking)
- `#check` and `#eval`

The type checker uses **normalization by evaluation (NbE)**: terms are
evaluated into semantic values, definitional equality is decided by quotation
and structural comparison, and evaluation uses a persistent environment.
Release builds enable LTO and `opt-level = 3`.

## Documentation

Full documentation lives in [`doc/`](doc/README.md):

- [doc/language.md](doc/language.md) — language reference
- [doc/engine.md](doc/engine.md) — kernel and elaborator architecture
- [doc/tutorial.md](doc/tutorial.md) — hands-on tutorial
- [doc/theorems.md](doc/theorems.md) — how the three classical theorems are proved
- [doc/roadmap.md](doc/roadmap.md) — current limitations and what comes next

## Usage

```sh
cargo run --release -- examples/basics.lean
```

or build the binary once:

```sh
cargo build --release
./target/release/rulean examples/proofs.lean
```

Each `#eval` / `#check` prints one line. Errors are reported as
`file:line:col: error: ...`.

## Language subset

```lean
-- definitions, with explicit arguments (like a kernel-facing Lean subset)
def id (α : Type) (x : α) : α := x
def compose (α β γ : Type) (f : β → γ) (g : α → β) (x : α) : γ := f (g x)

-- arithmetic reduces, so definitional equality works
def double (n : Nat) : Nat := n + n
example : double 3 = 6 := rfl

-- propositions are types; proofs are functions
def modus_ponens (p q : Prop) (hp : p) (h : p → q) : q := h hp

-- tactic blocks
example (p q : Prop) (hp : p) (h : p → q) : q := by exact h hp
example (p : Prop) (h : p) : p := by assumption

-- rewriting and sections
section Group
variable (G : Type)
variable (mul : G → G → G)
variable (one : G)
variable (inv : G → G)
variable (mul_assoc : (a b c : G) → mul (mul a b) c = mul a (mul b c))
variable (one_mul : (a : G) → mul one a = a)
variable (mul_one : (a : G) → mul a one = a)
variable (mul_right_inv : (a : G) → mul a (inv a) = one)

theorem inv_inv (a : G) : inv (inv a) = a := by
  rw [← one_mul (inv (inv a))];
  rw [← mul_right_inv a];
  rw [mul_assoc a (inv a) (inv (inv a))];
  rw [mul_right_inv (inv a)];
  rw [mul_one a]
end Group

-- records: constructor, projections, computation axioms, dot notation
structure Pair (α β : Type) where {
  fst : α,
  snd : β
}
example (α β : Type) (a : α) (b : β) :
    Eq α (Pair.fst α β (Pair.mk α β a b)) a := Pair.fst_mk α β a b
example (α β : Type) (p : Pair α β) : Eq α (p.fst) (Pair.fst α β p) :=
  Eq.refl α (Pair.fst α β p)

-- logic from the prelude (Church encodings)
example (p q : Prop) (hp : p) (hq : q) : And p q := And.intro p q hp hq
example (p : Prop) (h : Not (Not p)) : p := byContradiction p h

-- evaluation and checking
#eval double 21
#check id
```

Notable restrictions (intentionally, to keep the engine micro-sized):

- no user-declared recursors: `inductive` declarations get definitional
  recursors, but there are no indexed inductive types, no positivity check,
  and no dependent pattern matching
- implicit arguments are solved by unification, but they cannot be passed
  positionally; a class obligation's parameter must be implicit, and the
  first matching instance wins (the search backtracks when the elaboration
  does not typecheck)
- no universe polymorphism (`Prop` / `Type` / `Type n` only), no proof
  irrelevance, no function extensionality
- recursive definitions are structural: the recursive call must be on a
  smaller argument and must use the function's own arguments (an accumulator
  that changes is rejected); a general fixpoint is not supported
- `let` uses the `let x := e; body` form (semicolon, not layout)

## Examples

- `examples/basics.lean` — identity, const, composition, polymorphism
- `examples/nat.lean` — arithmetic and `rfl` on literals/definitions
- `examples/logic.lean` — propositional logic via Pi types
- `examples/proofs.lean` — proof terms, tactics, `let`, evaluation
- `examples/group.lean` — group theory in a `section`, proved by rewriting
- `examples/ring.lean` — ring theory: cancellation, `neg_neg`, `mul_zero`,
  `mul_neg`, and friends
- `examples/structures.lean` — records, projections, eta, dot notation
- `examples/inductive.lean` — inductive types, recursors, pattern matching
- `examples/quotient.lean` — the integers as a quotient of pairs of naturals,
  with addition and negation and their laws (commutativity, associativity,
  zero, double negation, `x + (-x) = 0`)
- `examples/typeclass.lean` — a class as a structure, an `instance`, and
  generic theorems whose class arguments are synthesised
- `examples/listlib.lean` — the List library written with structural
  recursion (`len`, `append`, `map`, `rev`, `sum`) and its first lemmas
- `examples/natlib.lean` — Nat arithmetic proved by induction (`add_comm` and
  friends)
- `examples/nat_ring.lean` — `ring` proofs for Nat polynomial identities,
  including numeral coefficients
- `examples/norm_num.lean` — closed Nat arithmetic proofs with `norm_num`
- `examples/orderlib.lean` — `Nat.lt` / `Nat.le` as existential relations,
  their basic order laws, and the finite type `Fin`
- `examples/corelib.lean` — products, dependent pairs, subtypes, function
  composition, equivalences, Boolean operations, and `Decidable`
- `examples/setlib.lean` — predicate sets, subset, union/intersection,
  complement/difference, image/preimage, and pointwise extensional laws
- `examples/fintype.lean` — finite types as complete, duplicate-free list
  enumerations, with Bool, Unit, and `Option Unit` instances; initial list-backed
  finite sets with proof-checked insertion, membership iff, and subset laws;
  list append/map laws, length, duplicate-freedom, and injective-map membership
  equivalence; injective finite-set image preserves cardinality;
  finite-type enumerations convert to finite sets without changing cardinality;
  `DecidableEq` instances for Bool, Unit, and `Option Unit`, plus decidable list
  and finite-set membership, with decidable propositions convertible to Bool;
  list deduplication by `DecidableEq` preserves `Nodup` and removes duplicates;
  `Finset.union` combines lists while removing shared elements, with membership,
  monotonicity, commutativity, associativity, and subset laws;
  Bool-predicate `Finset.filter` preserves duplicate-freedom and is a subset of
  its input; membership iff (`x ∈ filter p s ↔ x ∈ s ∧ p x = true`) and
  monotonicity (`s ⊆ t → filter p s ⊆ filter p t`);
  disjoint union with membership and cardinality laws
- `examples/multiset.lean` — multisets as the quotient of lists by permutation:
  occurrence counting from a Boolean equality test, `Perm` as count-equality
  with reflexivity, insertion, and append congruence, and lifted `count`,
  `cons`, and `append` operations whose well-definedness is representative
  independence; count laws (empty/cons/append), `cons` as singleton append,
  and append commutativity and associativity; concrete Bool computations
- `examples/pythagoras.lean` — the Pythagorean theorem (arithmetic and
  inner-product-space forms)
- `examples/ftc.lean` — the Fundamental Theorem of Calculus
- `examples/fta.lean` — the Fundamental Theorem of Algebra

## The three classical theorems

`examples/pythagoras.lean`, `examples/ftc.lean` and `examples/fta.lean` each
prove a headline theorem inside the engine:

- **Pythagoras.** The arithmetic form (a Pythagorean triple exists) is proved
  outright. The geometric form is proved in its algebraic shape: in an
  inner-product space, orthogonal vectors satisfy
  `⟨u+v, u+v⟩ = ⟨u,u⟩ + ⟨v,v⟩`, derived from bilinearity and commutativity by
  rewriting.
- **Fundamental Theorem of Calculus.** Part 1 (differentiating the integral
  recovers the integrand) is taken as the analytic axiom; part 2 (the integral
  of a derivative is the net change) is *derived* from it, using a
  mean-value-style lemma and basic algebra.
- **Fundamental Theorem of Algebra.** Liouville's theorem and the
  analytic facts about `1/p` are taken as axioms; the classical argument
  (no root → `1/p` is bounded and entire → constant → `p` constant) is
  *derived*, using classical logic from the prelude.

The point of these files is the shape of the development: real analysis and
complex analysis are axiomatized at the level where they are genuinely hard,
and everything above that level is machine-checked.

## Tests

```sh
cargo test
```

`tests/examples.rs` runs every file in `examples/` through the engine and
asserts they typecheck. Additional tests cover evaluation, definitional
equality, tactic behavior (including `rw`/`symm`), section variables,
structures and dot notation, the three classical theorems, and rejection of
invalid proofs. It also typechecks every Lean snippet in `doc/`, so the
documentation cannot go stale.

## Layout

| file | role |
| --- | --- |
| `src/lexer.rs` | tokens, comments, positions |
| `src/parser.rs` | recursive-descent + Pratt parser |
| `src/ast.rs` | surface syntax |
| `src/core.rs` | core terms, values, NbE, conversion, builtin prelude |
| `src/prelude.lean` | Church-encoded logic library, loaded before every file |
| `src/elab.rs` | bidirectional elaboration / type checking |
| `src/pretty.rs` | pretty printer for semantic values |
| `src/lib.rs` | command driver |
| `src/main.rs` | CLI |
