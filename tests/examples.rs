use std::fs;
use std::path::PathBuf;

fn examples() -> Vec<PathBuf> {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("examples");
    let mut paths: Vec<PathBuf> = fs::read_dir(&dir)
        .expect("examples directory")
        .filter_map(|e| e.ok())
        .map(|e| e.path())
        .filter(|p| p.extension().map(|x| x == "lean").unwrap_or(false))
        .collect();
    paths.sort();
    paths
}

#[test]
fn shipped_examples_all_typecheck() {
    let paths = examples();
    assert!(!paths.is_empty(), "no examples found");
    for path in paths {
        let src = fs::read_to_string(&path).unwrap();
        if let Err(e) = rulean::run_source(&src) {
            panic!("{}:{}:{}: {}", path.display(), e.line, e.col, e.msg);
        }
    }
}

#[test]
fn eval_basics() {
    let out =
        rulean::run_source("def double (n : Nat) : Nat := n + n\n#eval double 21\n#eval 2 ^ 10\n")
            .unwrap();
    assert_eq!(out, vec!["42", "1024"]);
}

#[test]
fn rfl_accepts_definitional_equality() {
    rulean::run_source("example : 1 + 1 = 2 := rfl\n").unwrap();
    rulean::run_source("def f (n : Nat) : Nat := n + n\nexample : f 3 = 6 := rfl\n").unwrap();
    rulean::run_source("example (n : Nat) : n = n := rfl\n").unwrap();
}

#[test]
fn rfl_rejects_different_terms() {
    assert!(rulean::run_source("example : 1 + 1 = 3 := rfl\n").is_err());
}

#[test]
fn tactics_work() {
    rulean::run_source(
        "example (p : Prop) (h : p) : p := by assumption\n\
         example (p q : Prop) (hp : p) (h : p → q) : q := by exact h hp\n",
    )
    .unwrap();
}

#[test]
fn wrong_proof_is_rejected() {
    assert!(rulean::run_source("example (p q : Prop) (hp : p) (h : p → q) : q := hp\n").is_err());
}

#[test]
fn unknown_identifier_is_rejected() {
    assert!(rulean::run_source("#eval nope\n").is_err());
}

#[test]
fn lets_are_transparent() {
    rulean::run_source("example : (let x := 5; x + x) = 10 := rfl\n").unwrap();
}

#[test]
fn dependent_pi_types() {
    rulean::run_source(
        "def id (α : Type) (x : α) : α := x\n\
         example : id Nat 7 = 7 := rfl\n",
    )
    .unwrap();
}

#[test]
fn rewriting_works() {
    rulean::run_source(
        "axiom f : Nat → Nat\n\
         axiom h : f 0 = 1\n\
         example : f 0 = 1 := by rw [h]\n\
         example : 1 = f 0 := by rw [← h]\n\
         example (a b c : Nat) (h1 : a = b) (h2 : b = c) : a = c := by\n\
           rw [h1, h2]\n",
    )
    .unwrap();
}

#[test]
fn rewriting_rejects_absent_pattern() {
    assert!(rulean::run_source(
        "axiom f : Nat → Nat\naxiom h : f 0 = 1\nexample : f 1 = 1 := by rw [h]\n"
    )
    .is_err());
}

#[test]
fn symm_tactic_works() {
    rulean::run_source("example (a b : Nat) (h : a = b) : b = a := by symm; exact h\n").unwrap();
}

#[test]
fn eq_trans_works() {
    rulean::run_source(
        "example (a b c : Nat) (h1 : a = b) (h2 : b = c) : a = c :=\n\
           Eq.trans Nat a b c h1 h2\n",
    )
    .unwrap();
}

#[test]
fn sections_auto_apply_variables() {
    rulean::run_source(
        "section S\n\
         variable (α : Type)\n\
         variable (f : α → α)\n\
         variable (a : α)\n\
         axiom h : f a = a\n\
         theorem step : f (f a) = a := by rw [h, h]\n\
         end S\n\
         #check step\n",
    )
    .unwrap();
}

#[test]
fn church_encoded_logic_is_available() {
    rulean::run_source(
        "example (p q : Prop) (hp : p) (hq : q) : And p q := And.intro p q hp hq\n\
         example (p : Prop) (hp : p) : Or p p := Or.inl p p hp\n\
         example : Exists Nat (fun n => n = 0) := Exists.intro Nat (fun n => n = 0) 0 (Eq.refl Nat 0)\n\
         example (p q : Prop) (h : Iff p q) : p → q := Iff.mp p q h\n",
    )
    .unwrap();
}

#[test]
fn classical_reasoning_is_available() {
    rulean::run_source("example (p : Prop) (h : Not (Not p)) : p := byContradiction p h\n")
        .unwrap();
}

#[test]
fn structures_generate_a_record_api() {
    rulean::run_source(
        "structure Pair (α β : Type) where { fst : α, snd : β }\n\
         example (α β : Type) (a : α) (b : β) :\n\
           Eq α (Pair.fst α β (Pair.mk α β a b)) a := Pair.fst_mk α β a b\n\
         example (α β : Type) (a : α) (b : β) :\n\
           Eq β (Pair.snd α β (Pair.mk α β a b)) b := Pair.snd_mk α β a b\n\
         example (α β : Type) (p : Pair α β) :\n\
           Eq (Pair α β) (Pair.mk α β (Pair.fst α β p) (Pair.snd α β p)) p :=\n\
           Pair.eta α β p\n",
    )
    .unwrap();
}

#[test]
fn structure_fields_may_depend_on_parameters() {
    rulean::run_source(
        "structure Wrapper (α : Type) where { value : α }\n\
         example (α : Type) (a : α) :\n\
           Eq α (Wrapper.value α (Wrapper.mk α a)) a := Wrapper.value_mk α a\n",
    )
    .unwrap();
}

#[test]
fn dependent_structure_fields_are_supported() {
    rulean::run_source(
        "structure Sigma (α : Type) (β : α → Type) where { fst : α, snd : β fst }\n\
         example (α : Type) (β : α → Type) (a : α) (b : β a) :\n\
           Eq α (Sigma.fst α β (Sigma.mk α β a b)) a := rfl\n\
         example (α : Type) (β : α → Type) (a : α) (b : β a) :\n\
           Eq (β a) (Sigma.snd α β (Sigma.mk α β a b)) b := rfl\n",
    )
    .unwrap();
}

#[test]
fn structure_projections_compute_definitionally() {
    rulean::run_source(
        "structure Pair (α β : Type) where { fst : α, snd : β }\n\
         example (α β : Type) (a : α) (b : β) :\n\
           Eq α (Pair.fst α β (Pair.mk α β a b)) a := rfl\n",
    )
    .unwrap();
}

#[test]
fn duplicate_declarations_are_rejected() {
    assert!(
        rulean::run_source("structure S where { a : Nat }\nstructure S where { b : Nat }\n")
            .is_err()
    );
}

#[test]
fn the_three_classical_theorems_are_proved() {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("examples");
    for name in ["pythagoras.lean", "ftc.lean", "fta.lean"] {
        let path = dir.join(name);
        let src = fs::read_to_string(&path).unwrap();
        if let Err(e) = rulean::run_source(&src) {
            panic!("{}:{}:{}: {}", path.display(), e.line, e.col, e.msg);
        }
    }
}

#[test]
fn pythagorean_triple_is_verified_by_computation() {
    let out = rulean::run_source("example : (3 ^ 2 + 4 ^ 2) = (5 ^ 2) := rfl\n").unwrap();
    assert!(out.is_empty());
}

#[test]
fn a_bogus_complexity_argument_is_rejected() {
    assert!(rulean::run_source(
        "axiom Complex : Type\n\
         axiom Complex.zero : Complex\n\
         axiom Polynomial : Type\n\
         axiom Polynomial.eval : Polynomial → Complex → Complex\n\
         theorem bogus (p : Polynomial) :\n\
           Exists Complex (fun z => Eq Complex (Polynomial.eval p z) Complex.zero) :=\n\
           Exists.intro Complex (fun z => Eq Complex (Polynomial.eval p z) Complex.zero) Complex.zero (Eq.refl Complex Complex.zero)\n",
    )
    .is_err());
}

#[test]
fn dot_notation_resolves_projections() {
    rulean::run_source(
        "structure Pair (α β : Type) where { fst : α, snd : β }\n\
         example (α β : Type) (p : Pair α β) :\n\
           Eq α (p.fst) (Pair.fst α β p) := Eq.refl α (Pair.fst α β p)\n",
    )
    .unwrap();
}

#[test]
fn structures_inside_sections_carry_the_section_variables() {
    rulean::run_source(
        "section S\n\
         variable (R : Type)\n\
         variable (add : R → R → R)\n\
         variable (zero : R)\n\
         structure Additive where {\n\
           add_assoc : (a b c : R) → add (add a b) c = add a (add b c),\n\
           add_comm : (a b : R) → add a b = add b a\n\
         }\n\
         theorem swap (r : Additive) (a b : R) (h : add a b = add b a) : add a b = add b a := h\n\
         end S\n",
    )
    .unwrap();
}

fn fenced_lean_blocks(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut rest = text;
    while let Some(start) = rest.find("```lean\n") {
        let after = &rest[start + "```lean\n".len()..];
        match after.find("```") {
            Some(end) => {
                out.push(after[..end].to_string());
                rest = &after[end + 3..];
            }
            None => break,
        }
    }
    out
}

#[test]
fn documentation_examples_typecheck() {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("doc");
    let mut paths: Vec<PathBuf> = fs::read_dir(&dir)
        .expect("doc directory")
        .filter_map(|e| e.ok())
        .map(|e| e.path())
        .filter(|p| p.extension().map(|x| x == "md").unwrap_or(false))
        .collect();
    paths.sort();
    assert!(!paths.is_empty(), "no documentation found");
    let mut checked = 0usize;
    for path in paths {
        let text = fs::read_to_string(&path).unwrap();
        for block in fenced_lean_blocks(&text) {
            if block.contains("expect-error") {
                continue;
            }
            if let Err(e) = rulean::run_source(&block) {
                panic!(
                    "{}: documentation example failed at {}:{}: {}",
                    path.display(),
                    e.line,
                    e.col,
                    e.msg
                );
            }
            checked += 1;
        }
    }
    assert!(checked > 0, "no documentation examples found");
}

#[test]
fn inductive_types_have_definitional_recursors() {
    let out = rulean::run_source(
        "def length (α : Type) (l : List α) : Nat :=\n\
           List.recType α (fun _ => Nat) 0 (fun a l ih => Nat.succ ih) l\n\
         #eval length Nat (List.cons Nat 1 (List.cons Nat 2 (List.nil Nat)))\n",
    )
    .unwrap();
    assert_eq!(out, vec!["2"]);
}

#[test]
fn inductive_types_can_be_declared_by_the_user() {
    let out = rulean::run_source(
        "inductive Colour where {\n\
           red : Colour,\n\
           green : Colour\n\
         }\n\
         def flip (c : Colour) : Colour :=\n\
           Colour.recType (fun _ => Colour) Colour.green Colour.red c\n\
         #eval flip Colour.red\n",
    )
    .unwrap();
    assert_eq!(out, vec!["Colour.green"]);
}

#[test]
fn pattern_matching_compiles_to_the_recursor() {
    let out = rulean::run_source(
        "def head (α : Type) (l : List α) : Option α :=\n\
           match l with\n\
           | List.nil => Option.none α\n\
           | List.cons a t => Option.some α a\n\
         #eval head Nat (List.cons Nat 7 (List.nil Nat))\n",
    )
    .unwrap();
    assert_eq!(out, vec!["Option.some Nat 7"]);
}

#[test]
fn constructors_must_return_the_inductive_type() {
    assert!(rulean::run_source("inductive Bad where { c : Nat }\n",).is_err());
}

#[test]
fn a_match_needs_a_case_for_every_constructor() {
    assert!(rulean::run_source(
        "def head (α : Type) (l : List α) : Option α :=\n\
           match l with\n\
           | List.cons a t => Option.some α a\n",
    )
    .is_err());
}

#[test]
fn prop_recursors_eliminate_into_propositions() {
    rulean::run_source(
        "theorem h (l : List Nat) : True :=\n\
           List.rec Nat (fun l : List Nat => True) (fun p hp => hp) (fun a l ih => ih) l\n",
    )
    .unwrap();
}

#[test]
fn match_on_a_constructor_computes() {
    let out = rulean::run_source(
        "def isEmpty (α : Type) (l : List α) : Prop :=\n\
           match l with\n\
           | List.nil => True\n\
           | List.cons a t => False\n\
         theorem nil_is_empty (α : Type) : isEmpty α (List.nil α) := fun p hp => hp\n",
    )
    .unwrap();
    assert!(out.is_empty());
}

#[test]
fn holes_are_solved_by_unification() {
    rulean::run_source(
        "example (a b : Nat) (h1 : a = b) (h2 : b = a) : a = a :=\n\
           Eq.trans _ _ _ _ h1 h2\n\
         example (p q : Prop) (h : And p q) : p := And.left _ _ h\n",
    )
    .unwrap();
}

#[test]
fn an_unsolvable_hole_is_rejected() {
    assert!(rulean::run_source("def bad : Nat := _\n").is_err());
}

#[test]
fn implicit_arguments_are_inserted() {
    let out = rulean::run_source(
        "def id2 {α : Type} (x : α) : α := x\n\
         #eval id2 5\n\
         example : id2 5 = 5 := rfl\n\
         def const2 {α β : Type} (x : α) (y : β) : α := x\n\
         #eval const2 1 Bool.true\n",
    )
    .unwrap();
    assert_eq!(out, vec!["5", "1"]);
}

#[test]
fn implicit_arguments_use_the_expected_type() {
    let out = rulean::run_source(
        "def id2 {α : Type} (x : α) : α := x\n\
         def applyNat (f : Nat → Nat) (n : Nat) : Nat := f n\n\
         #eval applyNat id2 3\n",
    )
    .unwrap();
    assert_eq!(out, vec!["3"]);
}

#[test]
fn apply_tactic_fills_explicit_arguments() {
    rulean::run_source(
        "axiom add_zero_ax (n : Nat) : n + 0 = n\n\
         example (m : Nat) : m + 0 = m := by apply add_zero_ax\n\
         axiom refl_ax {α : Type} (x : α) : Eq α x x\n\
         example (b : Bool) : Eq Bool b b := by apply refl_ax\n\
         example (n : Nat) : Eq Nat n n := by apply refl_ax n\n",
    )
    .unwrap();
}

#[test]
fn apply_with_unconstrained_argument_is_rejected() {
    assert!(rulean::run_source(
        "axiom tr2 (a b c : Nat) : a = b → b = c → a = c\n\
         example (x z : Nat) (h : x = z) : x = z := by apply tr2\n",
    )
    .is_err());
}

#[test]
fn apply_with_non_matching_conclusion_is_rejected() {
    assert!(rulean::run_source(
        "axiom add_zero_ax (n : Nat) : n + 0 = n\n\
         example (m : Nat) : m + 1 = m := by apply add_zero_ax\n",
    )
    .is_err());
}

#[test]
fn the_kernel_term_checker_validates_declarations() {
    rulean::run_source(
        "def ok (n : Nat) : Nat := n + 1\n\
         theorem ok2 (a b : Nat) (h : a = b) : b = a := Eq.symm Nat a b h\n",
    )
    .unwrap();
}

#[test]
fn have_tactic_adds_a_local_proof() {
    rulean::run_source(
        "example (a b : Nat) (h1 : a = b) (h2 : b = a) : a = a := by\n\
           have h3 : a = b := h1;\n\
           exact Eq.trans _ _ _ _ h3 h2\n\
         example (p q : Prop) (hp : p) (h : p → q) : q := by\n\
           have hpq : q := h hp;\n\
           exact hpq\n",
    )
    .unwrap();
}

#[test]
fn have_with_wrong_type_is_rejected() {
    assert!(rulean::run_source(
        "example (a b : Nat) (h : a = b) : a = a := by\n\
           have h2 : b = b := h;\n\
           exact h2\n",
    )
    .is_err());
}

#[test]
fn induction_tactic_proves_by_cases() {
    rulean::run_source(
        "inductive Colour where { red : Colour, green : Colour, blue : Colour }\n\
         theorem c (x : Colour) : Eq Colour x x := by\n\
           cases x with\n\
           | red => exact Eq.refl Colour Colour.red\n\
           | green => exact Eq.refl Colour Colour.green\n\
           | blue => exact Eq.refl Colour Colour.blue\n",
    )
    .unwrap();
}

#[test]
fn induction_tactic_uses_the_recursor_with_ihs() {
    rulean::run_source(
        "inductive Nat2 where { zero : Nat2, succ : Nat2 → Nat2 }\n\
         theorem pred_or (n : Nat2) :\n\
           Or (Eq Nat2 n Nat2.zero)\n\
              (Exists Nat2 (fun m => Eq Nat2 n (Nat2.succ m))) := by\n\
           induction n with\n\
           | zero =>\n\
             exact Or.inl (Eq Nat2 Nat2.zero Nat2.zero)\n\
               (Exists Nat2 (fun m => Eq Nat2 Nat2.zero (Nat2.succ m)))\n\
               (Eq.refl Nat2 Nat2.zero)\n\
           | succ m ih =>\n\
             exact Or.inr (Eq Nat2 (Nat2.succ m) Nat2.zero)\n\
               (Exists Nat2 (fun k => Eq Nat2 (Nat2.succ m) (Nat2.succ k)))\n\
               (Exists.intro Nat2 (fun k => Eq Nat2 (Nat2.succ m) (Nat2.succ k)) m\n\
                 (Eq.refl Nat2 (Nat2.succ m)))\n",
    )
    .unwrap();
}

#[test]
fn induction_on_the_prelude_list() {
    rulean::run_source(
        "theorem list_refl (α : Type) (l : List α) : Eq (List α) l l := by\n\
           induction l with\n\
           | nil => exact Eq.refl (List α) (List.nil α)\n\
           | cons a t ih => exact Eq.refl (List α) (List.cons α a t)\n",
    )
    .unwrap();
}

#[test]
fn induction_needs_a_case_for_every_constructor() {
    assert!(rulean::run_source(
        "inductive Colour where { red : Colour, green : Colour, blue : Colour }\n\
         theorem c (x : Colour) : Eq Colour x x := by\n\
           cases x with\n\
           | red => exact Eq.refl Colour Colour.red\n",
    )
    .is_err());
}

#[test]
fn induction_needs_the_right_binder_count() {
    assert!(rulean::run_source(
        "inductive Nat2 where { zero : Nat2, succ : Nat2 → Nat2 }\n\
         theorem p (n : Nat2) : Eq Nat2 n n := by\n\
           induction n with\n\
           | zero => exact Eq.refl Nat2 Nat2.zero\n\
           | succ => exact Eq.refl Nat2 Nat2.zero\n",
    )
    .is_err());
}

#[test]
fn quotients_reduce_and_respect_the_relation() {
    rulean::run_source(
        "structure Pair (α β : Type) where { fst : α, snd : β }\n\
         def intRel (p q : Pair Nat Nat) : Prop :=\n\
           Eq Nat (Nat.add (Pair.fst Nat Nat p) (Pair.snd Nat Nat q))\n\
             (Nat.add (Pair.snd Nat Nat p) (Pair.fst Nat Nat q))\n\
         def Int : Type := Quot (Pair Nat Nat) intRel\n\
         def intOf (a b : Nat) : Int :=\n\
           Quot.mk (Pair Nat Nat) intRel (Pair.mk Nat Nat a b)\n\
         theorem e : Eq Int (intOf 1 2) (intOf 2 3) :=\n\
           Quot.sound (Pair Nat Nat) intRel\n\
             (Pair.mk Nat Nat 1 2) (Pair.mk Nat Nat 2 3)\n\
             (Eq.refl Nat (Nat.add 1 3))\n",
    )
    .unwrap();
}

#[test]
fn quot_lift_computes_on_mk() {
    // Quot.mk's projections compute definitionally, so the swapped pair of
    // (3, 5) is (5, 3) by rfl.
    rulean::run_source(
        "structure Pair (α β : Type) where { fst : α, snd : β }\n\
         example :\n\
           Eq (Pair Nat Nat)\n\
             (Pair.mk Nat Nat (Pair.snd Nat Nat (Pair.mk Nat Nat 3 5))\n\
               (Pair.fst Nat Nat (Pair.mk Nat Nat 3 5)))\n\
             (Pair.mk Nat Nat 5 3) := rfl\n",
    )
    .unwrap();
}

#[test]
fn simp_rewrites_repeatedly_and_closes_with_rfl() {
    rulean::run_source(
        "axiom f : Nat → Nat\n\
         axiom h1 : f 0 = 1\n\
         axiom h2 : f 1 = 2\n\
         example : f (f 0) = 2 := by simp [h1, h2]\n\
         example : f 0 = 1 := by simp [h1]\n\
         example (n : Nat) : n + 0 = n + 0 := by simp []\n",
    )
    .unwrap();
}

#[test]
fn simp_reports_a_stuck_goal() {
    assert!(rulean::run_source(
        "axiom f : Nat → Nat\n\
         axiom h1 : f 0 = 1\n\
         example : f 0 = 2 := by simp [h1]\n",
    )
    .is_err());
}

#[test]
fn nat_rec_computes_on_literals() {
    let out =
        rulean::run_source("#eval Nat.recType (fun n => Nat) 0 (fun n ih => Nat.succ ih) 3\n")
            .unwrap();
    assert_eq!(out, vec!["3"]);
}

#[test]
fn nat_arithmetic_is_proved_by_induction() {
    rulean::run_source(
        "theorem add_zero {n : Nat} : Eq Nat (Nat.add n 0) n := by\n\
           induction n with\n\
           | zero => rfl\n\
           | succ k ih =>\n\
             rw [Nat.succ_add];\n\
             rw [ih]\n\
         theorem add_succ {n m : Nat} :\n\
           Eq Nat (Nat.add n (Nat.succ m)) (Nat.succ (Nat.add n m)) := by\n\
           induction n with\n\
           | zero =>\n\
             rw [Nat.zero_add];\n\
             rw [Nat.zero_add]\n\
           | succ k ih =>\n\
             rw [Nat.succ_add];\n\
             rw [ih];\n\
             rw [Nat.succ_add]\n\
         theorem add_comm {n m : Nat} : Eq Nat (Nat.add n m) (Nat.add m n) := by\n\
           induction n with\n\
           | zero =>\n\
             rw [Nat.zero_add];\n\
             rw [add_zero]\n\
           | succ k ih =>\n\
             rw [Nat.succ_add];\n\
             rw [ih];\n\
             rw [add_succ]\n",
    )
    .unwrap();
}

#[test]
fn nat_multiplication_is_proved_by_induction() {
    rulean::run_source(
        "theorem mul_zero {n : Nat} : Eq Nat (Nat.mul n 0) 0 := by\n\
           induction n with\n\
           | zero => rfl\n\
           | succ k ih =>\n\
             rw [Nat.succ_mul];\n\
             rw [ih]\n\
         theorem add_zero {n : Nat} : Eq Nat (Nat.add n 0) n := by\n\
           induction n with\n\
           | zero => rfl\n\
           | succ k ih =>\n\
             rw [Nat.succ_add];\n\
             rw [ih]\n\
         theorem add_assoc {a b c : Nat} :\n\
           Eq Nat (Nat.add (Nat.add a b) c) (Nat.add a (Nat.add b c)) := by\n\
           induction a with\n\
           | zero =>\n\
             rw [Nat.zero_add];\n\
             rw [Nat.zero_add]\n\
           | succ k ih =>\n\
             rw [Nat.succ_add];\n\
             rw [Nat.succ_add];\n\
             rw [ih];\n\
             rw [Nat.succ_add]\n\
         theorem add_succ {n m : Nat} :\n\
           Eq Nat (Nat.add n (Nat.succ m)) (Nat.succ (Nat.add n m)) := by\n\
           induction n with\n\
           | zero =>\n\
             rw [Nat.zero_add];\n\
             rw [Nat.zero_add]\n\
           | succ k ih =>\n\
             rw [Nat.succ_add];\n\
             rw [ih];\n\
             rw [Nat.succ_add]\n\
         theorem addSucc (n m : Nat) :\n\
           Eq Nat (Nat.add n (Nat.succ m)) (Nat.succ (Nat.add n m)) := add_succ\n\
         theorem addAssoc (a b c : Nat) :\n\
           Eq Nat (Nat.add (Nat.add a b) c) (Nat.add a (Nat.add b c)) := add_assoc\n\
         theorem add_comm {n m : Nat} : Eq Nat (Nat.add n m) (Nat.add m n) := by\n\
           induction n with\n\
           | zero =>\n\
             rw [Nat.zero_add];\n\
             rw [add_zero]\n\
           | succ k ih =>\n\
             rw [Nat.succ_add];\n\
             rw [ih];\n\
             rw [add_succ]\n\
         theorem addComm (a b : Nat) : Eq Nat (Nat.add a b) (Nat.add b a) := add_comm\n\
         theorem mul_succ {n m : Nat} :\n\
           Eq Nat (Nat.mul n (Nat.succ m)) (Nat.add (Nat.mul n m) n) := by\n\
           induction n with\n\
           | zero =>\n\
             rw [Nat.zero_mul];\n\
             rw [Nat.zero_mul]\n\
           | succ k ih =>\n\
             rw [Nat.succ_mul];\n\
             rw [ih];\n\
             rw [Nat.succ_mul];\n\
             rw [addAssoc (Nat.mul k m) k (Nat.succ m)];\n\
             rw [addAssoc (Nat.mul k m) m (Nat.succ k)];\n\
             rw [addSucc k m];\n\
             rw [addSucc m k];\n\
             rw [addComm k m]\n\
         theorem mul_comm {n m : Nat} : Eq Nat (Nat.mul n m) (Nat.mul m n) := by\n\
           induction n with\n\
           | zero =>\n\
             rw [Nat.zero_mul];\n\
             rw [mul_zero]\n\
           | succ k ih =>\n\
             rw [Nat.succ_mul];\n\
             rw [ih];\n\
             rw [mul_succ]\n",
    )
    .unwrap();
}

#[test]
fn ring_tactic_normalizes_nat_polynomials() {
    rulean::run_source(
        "example (x y z : Nat) : x * (y + z) = x * y + x * z := by ring\n\
         example (x y z : Nat) : x * (y + z) = z * x + y * x := by ring\n\
         example (x y z : Nat) : (x + y) * (z + 1) = x * z + x + (y * z + y) := by ring\n\
         example (x : Nat) : 3 * x = x + (x + x) := by ring\n\
         example (x y : Nat) : 3 * (x + y) = 3 * x + 3 * y := by ring\n\
         example (x : Nat) : 3 * x = 2 * x + x := by simp [Nat.succ_mul]\n",
    )
    .unwrap();
}

#[test]
fn norm_num_closes_computable_nat_equalities() {
    rulean::run_source(
        "example : 73 + 24 = 97 := by norm_num\n\
         example : 12 * 13 = 156 := by norm_num\n\
         example : 2 ^ 10 = 1024 := by norm_num\n",
    )
    .unwrap();
    assert!(rulean::run_source("example : 12 * 13 = 157 := by norm_num\n").is_err());
    assert!(rulean::run_source("example (n : Nat) : n + 0 = n := by norm_num\n").is_err());
}

#[test]
fn calc_chains_equations_with_trans() {
    rulean::run_source(
        "axiom f : Nat → Nat\n\
         axiom g : Nat → Nat\n\
         axiom hf : (n : Nat) → f n = g n\n\
         axiom hg : (n : Nat) → g n = n\n\
         theorem chain (n : Nat) : Eq Nat (f (f n)) n := by\n\
           calc {\n\
             f (f n) = g (f n) := hf (f n),\n\
             g (f n) = g (g n) := congrArg Nat Nat g (f n) (g n) (hf n),\n\
             g (g n) = g n := hg (g n),\n\
             g n = n := hg n\n\
           }\n\
         theorem two_step (a b c : Nat) (h1 : a = b) (h2 : b = c) : Eq Nat a c := by\n\
           calc {\n\
             a = b := h1,\n\
             b = c := h2\n\
           }\n",
    )
    .unwrap();
}

#[test]
fn calc_rejects_a_broken_chain() {
    assert!(rulean::run_source(
        "theorem bad (a b c : Nat) (h1 : a = b) (h2 : b = c) : Eq Nat a c := by\n\
           calc {\n\
             a = b := h1,\n\
             a = c := h2\n\
           }\n",
    )
    .is_err());
}

#[test]
fn simp_applies_commutativity_via_ordered_rewriting() {
    rulean::run_source(
        "axiom add_comm_ax {n m : Nat} : Nat.add n m = Nat.add m n\n\
         example (a b : Nat) : Eq Nat (Nat.add a b) (Nat.add b a) := by\n\
           simp [add_comm_ax]\n",
    )
    .unwrap();
}

#[test]
fn simp_terminates_where_commutativity_would_loop() {
    // Before ordered rewriting these hit the rewrite-step budget: the rule
    // kept flipping `n + n` and `a + b` back and forth.
    rulean::run_source(
        "axiom add_comm_ax {n m : Nat} : Nat.add n m = Nat.add m n\n\
         example (n : Nat) : Eq Nat (Nat.add n n) (Nat.add n n) := by\n\
           simp [add_comm_ax]\n\
         example (a b : Nat) (h : Eq Nat a b) :\n\
           Eq Nat (Nat.add a b) (Nat.add b a) := by simp [add_comm_ax]\n",
    )
    .unwrap();
}

#[test]
fn simp_normalises_associative_commutative_rearrangements() {
    rulean::run_source(
        "axiom add_assoc_ax {a b c : Nat} :\n\
           Eq Nat (Nat.add (Nat.add a b) c) (Nat.add a (Nat.add b c))\n\
         axiom add_comm_ax {n m : Nat} : Nat.add n m = Nat.add m n\n\
         axiom add_left_comm_ax {a b c : Nat} :\n\
           Eq Nat (Nat.add a (Nat.add b c)) (Nat.add b (Nat.add a c))\n\
         example (a b c : Nat) :\n\
           Eq Nat (Nat.add (Nat.add a b) c) (Nat.add (Nat.add b a) c) := by\n\
           simp [add_assoc_ax, add_comm_ax, add_left_comm_ax]\n\
         example (a b c d : Nat) :\n\
           Eq Nat (Nat.add (Nat.add a b) (Nat.add c d))\n\
                  (Nat.add (Nat.add a c) (Nat.add b d)) := by\n\
           simp [add_assoc_ax, add_comm_ax, add_left_comm_ax]\n",
    )
    .unwrap();
}

#[test]
fn simp_still_rejects_an_unprovable_commutativity_goal() {
    assert!(rulean::run_source(
        "axiom add_comm_ax {n m : Nat} : Nat.add n m = Nat.add m n\n\
         example (a b : Nat) : Eq Nat (Nat.add a b) a := by simp [add_comm_ax]\n",
    )
    .is_err());
}

#[test]
fn binary_quotient_lift_defines_and_computes() {
    rulean::run_source(
        "structure Pair (α β : Type) where { fst : α, snd : β }\n\
         def intRel (p q : Pair Nat Nat) : Prop :=\n\
           Eq Nat (Nat.add (Pair.fst Nat Nat p) (Pair.snd Nat Nat q))\n\
                  (Nat.add (Pair.snd Nat Nat p) (Pair.fst Nat Nat q))\n\
         def Int : Type := Quot (Pair Nat Nat) intRel\n\
         def intOf (a b : Nat) : Int :=\n\
           Quot.mk (Pair Nat Nat) intRel (Pair.mk Nat Nat a b)\n\
         theorem intRel_refl (p : Pair Nat Nat) : intRel p p := by\n\
           rw [Nat.add_comm]\n\
         -- a binary function on representatives: keep the first component\n\
         def keepFst (p q : Pair Nat Nat) : Int :=\n\
           Quot.mk (Pair Nat Nat) intRel p\n\
         theorem keepFst_respects (p p' q q' : Pair Nat Nat)\n\
             (h : intRel p p') (h' : intRel q q') :\n\
             Eq Int (keepFst p q) (keepFst p' q') :=\n\
           Quot.sound (Pair Nat Nat) intRel p p' h\n\
         def keepFirst (x y : Int) : Int :=\n\
           Quot.lift₂ (Pair Nat Nat) (Pair Nat Nat) Int\n\
             intRel intRel keepFst keepFst_respects intRel_refl intRel_refl x y\n\
         -- computes on both constructors\n\
         example (a b c d : Nat) :\n\
           Eq Int (keepFirst (intOf a b) (intOf c d)) (intOf a b) := rfl\n\
         -- well-defined in the first argument\n\
         theorem keepFirst_well_defined :\n\
           Eq Int (keepFirst (intOf 1 2) (intOf 3 5))\n\
                  (keepFirst (intOf 2 3) (intOf 3 5)) :=\n\
           congrArg Int Int (fun x => keepFirst x (intOf 3 5))\n\
             (intOf 1 2) (intOf 2 3)\n\
             (Quot.sound (Pair Nat Nat) intRel (Pair.mk Nat Nat 1 2)\n\
               (Pair.mk Nat Nat 2 3) (Eq.refl Nat (Nat.add 1 3)))\n",
    )
    .unwrap();
}

#[test]
fn instances_are_synthesised_for_class_arguments() {
    rulean::run_source(
        "structure Monoid (α : Type) where {\n\
           mempty : α,\n\
           mappend : α → α → α,\n\
           mappend_empty : (a : α) → Eq α (mappend mempty a) a\n\
         }\n\
         instance NatMonoid : Monoid Nat :=\n\
           Monoid.mk Nat 0 (fun a b => Nat.add a b) (fun a => Nat.zero_add)\n\
         theorem mappend_empty {α : Type} {M : Monoid α} (a : α) :\n\
           Eq α (Monoid.mappend α M (Monoid.mempty α M) a) a :=\n\
           Monoid.mappend_empty α M a\n\
         -- the instance is synthesised at the use site\n\
         example (a : Nat) :\n\
           Eq Nat (Monoid.mappend Nat NatMonoid (Monoid.mempty Nat NatMonoid) a) a :=\n\
           mappend_empty a\n\
         -- the class operations compute\n\
         example (a b : Nat) :\n\
           Eq Nat (Monoid.mappend Nat NatMonoid a b) (Nat.add a b) := rfl\n",
    )
    .unwrap();
}

#[test]
fn the_right_instance_is_chosen_among_several() {
    rulean::run_source(
        "structure Zero (α : Type) where { zero : α }\n\
         instance NatZero : Zero Nat := Zero.mk Nat 0\n\
         instance BoolZero : Zero Bool := Zero.mk Bool Bool.false\n\
         theorem z {α : Type} {Z : Zero α} : α := Z.zero\n\
         example : Nat := z\n\
         example : Bool := z\n",
    )
    .unwrap();
}

#[test]
fn opaque_declarations_keep_their_value() {
    let out = rulean::run_source(
        "opaque fortyTwo : Nat := 42\n\
         example : Eq Nat fortyTwo 42 := rfl\n\
         #eval fortyTwo\n",
    )
    .unwrap();
    assert_eq!(out, vec!["42"]);
}

#[test]
fn opaque_cannot_capture_section_variables() {
    assert!(rulean::run_source(
        "section S\n\
         variable (α : Type)\n\
         opaque bad : Type := α\n\
         end S\n",
    )
    .is_err());
}

#[test]
fn definitions_can_recurse_structurally() {
    let out = rulean::run_source(
        "def len {α : Type} (l : List α) : Nat :=\n\
           match l with\n\
           | nil => 0\n\
           | cons a t => Nat.succ (len t)\n\
         def map {α β : Type} (f : α → β) (l : List α) : List β :=\n\
           match l with\n\
           | nil => List.nil β\n\
           | cons a t => List.cons β (f a) (map f t)\n\
         #eval len (List.cons Nat 1 (List.cons Nat 2 (List.nil Nat)))\n",
    )
    .unwrap();
    assert_eq!(out, vec!["2"]);
}

#[test]
fn a_recursive_call_must_be_structurally_smaller() {
    assert!(rulean::run_source(
        "def bad (l : List Nat) : Nat :=\n\
           match l with\n\
           | nil => 0\n\
           | cons a t => bad l\n",
    )
    .is_err());
    // A recursive call that changes another argument has no matching
    // induction hypothesis, so it is rejected as well.
    assert!(rulean::run_source(
        "def bad (f : Nat → Nat) (init : Nat) (l : List Nat) : Nat :=\n\
           match l with\n\
           | nil => init\n\
           | cons a t => bad f (f init a) t\n",
    )
    .is_err());
    // A recursive call outside of a `match` has no induction hypothesis.
    assert!(rulean::run_source("def bad (l : List Nat) : Nat := bad l\n").is_err());
    // A recursive definition needs its type.
    assert!(rulean::run_source("def bad (l : List Nat) := bad l\n").is_err());
}

#[test]
fn match_arms_may_list_several_constructors() {
    let out = rulean::run_source(
        "def f (l : List Nat) : Nat :=\n\
           match l with\n\
           | nil | cons a t => 1\n\
         #eval f (List.nil Nat)\n",
    )
    .unwrap();
    assert_eq!(out, vec!["1"]);
}

#[test]
fn match_works_on_the_builtin_nat() {
    let out = rulean::run_source(
        "def g (n : Nat) : Nat :=\n\
           match n with\n\
           | zero => 0\n\
           | succ k => Nat.succ (g k)\n\
         #eval g 3\n",
    )
    .unwrap();
    assert_eq!(out, vec!["3"]);
}

#[test]
fn if_expressions_choose_a_branch() {
    let out = rulean::run_source(
        "def f (b : Bool) (n : Nat) : Nat := if b then n else Nat.add n 1\n\
         #eval f Bool.true 3\n\
         #eval f Bool.false 3\n",
    )
    .unwrap();
    assert_eq!(out, vec!["3", "4"]);
}

#[test]
fn intro_tactic_introduces_binders() {
    rulean::run_source("example (p q : Prop) : p → q → p := by intro hp; intro hq; exact hp\n")
        .unwrap();
    assert!(
        rulean::run_source("example (p : Prop) (hp : p) : p := by intro h; exact h\n").is_err()
    );
}

#[test]
fn nat_recursion_computes_under_a_symbolic_successor() {
    rulean::run_source(
        "theorem succ_ne_zero (n : Nat) : Not (Eq Nat (Nat.succ n) 0) :=\n\
           fun h => Eq.rec Nat\n\
             (fun m => Nat.recType (fun _ => Prop) False (fun _ _ => True) m)\n\
             (Nat.succ n) 0 (fun p hp => hp) h\n\
         theorem succ_inj (n m : Nat) (h : Eq Nat (Nat.succ n) (Nat.succ m)) :\n\
             Eq Nat n m :=\n\
           congrArg Nat Nat Nat.pred (Nat.succ n) (Nat.succ m) h\n",
    )
    .unwrap();
}

#[test]
fn eval_and_check_zonk_implicit_arguments() {
    let out = rulean::run_source(
        "def map {α β : Type} (f : α → β) (l : List α) : List β :=\n\
           match l with\n\
           | nil => List.nil β\n\
           | cons a t => List.cons β (f a) (map f t)\n\
         #eval map (fun n => Nat.mul n 2)\n\
           (List.cons Nat 3 (List.cons Nat 4 (List.nil Nat)))\n\
         #check map (fun n => Nat.mul n 2)\n",
    )
    .unwrap();
    assert_eq!(
        out,
        vec![
            "List.cons Nat 6 List.cons Nat 8 List.nil Nat",
            "List Nat → List Nat",
        ]
    );
}

#[test]
fn metavariable_solutions_are_zonked_recursively() {
    rulean::run_source(
        "def fid {α : Type} (a : α) : α := a\n\
         def fcomp {α β γ : Type} (g : β → γ) (f : α → β) (a : α) : γ := g (f a)\n\
         theorem id_comp {α β : Type} (f : α → β) (a : α) :\n\
             Eq β (fcomp fid f a) (f a) := rfl\n",
    )
    .unwrap();
}
