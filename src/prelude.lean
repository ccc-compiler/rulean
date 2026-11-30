-- Church-encoded logic, loaded before every source file.

axiom Bool.rec (motive : Bool → Prop) :
  motive Bool.true → motive Bool.false → (b : Bool) → motive b
axiom Bool.recType (motive : Bool → Type) :
  motive Bool.true → motive Bool.false → (b : Bool) → motive b

def False : Prop := (p : Prop) → p
def True : Prop := (p : Prop) → p → p
def Not (p : Prop) : Prop := p → False
def And (p q : Prop) : Prop := (r : Prop) → (p → q → r) → r
def Or (p q : Prop) : Prop := (r : Prop) → (p → r) → (q → r) → r
def Exists (α : Type) (p : α → Prop) : Prop :=
  (r : Prop) → ((x : α) → p x → r) → r
def Iff (p q : Prop) : Prop := And (p → q) (q → p)
def Ne (α : Type) (a b : α) : Prop := Not (Eq α a b)

theorem False.elim (p : Prop) (h : False) : p := h p

theorem And.intro (p q : Prop) (hp : p) (hq : q) : And p q :=
  fun r h => h hp hq
theorem And.left (p q : Prop) (h : And p q) : p :=
  h p (fun hp hq => hp)
theorem And.right (p q : Prop) (h : And p q) : q :=
  h q (fun hp hq => hq)
theorem And.elim (p q r : Prop) (h : And p q) (k : p → q → r) : r :=
  h r k

theorem Or.inl (p q : Prop) (hp : p) : Or p q :=
  fun r hl hr => hl hp
theorem Or.inr (p q : Prop) (hq : q) : Or p q :=
  fun r hl hr => hr hq
theorem Or.elim (p q r : Prop) (h : Or p q) (hp : p → r) (hq : q → r) : r :=
  h r hp hq

theorem Exists.intro (α : Type) (p : α → Prop) (x : α) (h : p x) : Exists α p :=
  fun r k => k x h
theorem Exists.elim (α : Type) (p : α → Prop) (r : Prop)
    (h : Exists α p) (k : (x : α) → p x → r) : r :=
  h r k

theorem Iff.intro (p q : Prop) (hpq : p → q) (hqp : q → p) : Iff p q :=
  And.intro (p → q) (q → p) hpq hqp
theorem Iff.mp (p q : Prop) (h : Iff p q) : p → q :=
  And.left (p → q) (q → p) h
theorem Iff.mpr (p q : Prop) (h : Iff p q) : q → p :=
  And.right (p → q) (q → p) h

theorem Not.elim (p q : Prop) (h : Not p) (hp : p) : q :=
  False.elim q (h hp)

-- Classical reasoning is an explicit axiom, so the constructive core stays
-- separate from proofs that genuinely need it.
axiom classical : (p : Prop) → Not (Not p) → p
theorem byContradiction (p : Prop) (h : Not (Not p)) : p := classical p h

-- Inductive types with definitional recursors.
inductive List (α : Type) where {
  nil : List α,
  cons : α → List α → List α
}

inductive Option (α : Type) where {
  none : Option α,
  some : α → Option α
}

-- Function congruence (derivable from Eq.rec; stated as an axiom here).
axiom congrArg (α β : Type) (f : α → β) (a b : α) (h : Eq α a b) :
    Eq β (f a) (f b)

-- Recursion on the builtin Nat.  The types are declared here; the kernel
-- supplies the reduction on literal scrutinees (see install_nat_rec).
axiom Nat.rec (m : Nat → Prop) :
    m 0 → ((n : Nat) → m n → m (Nat.succ n)) → (n : Nat) → m n
axiom Nat.recType (m : Nat → Type) :
    m 0 → ((n : Nat) → m n → m (Nat.succ n)) → (n : Nat) → m n

-- The defining equations of Nat.add that the builtin op only realises on
-- literals; everything else in the Nat library is derived from these.
axiom Nat.zero_add {n : Nat} : Eq Nat (Nat.add 0 n) n
axiom Nat.succ_add {n m : Nat} :
    Eq Nat (Nat.add (Nat.succ n) m) (Nat.succ (Nat.add n m))
axiom Nat.zero_mul {m : Nat} : Eq Nat (Nat.mul 0 m) 0
axiom Nat.succ_mul {n m : Nat} :
    Eq Nat (Nat.mul (Nat.succ n) m) (Nat.add (Nat.mul n m) m)

-- Quotient types: the types are declared here; the kernel supplies the
-- computation for Quot, Quot.mk, Quot.lift and Quot.ind (see install_quot).
axiom Quot (α : Type) (r : α → α → Prop) : Type
axiom Quot.mk (α : Type) (r : α → α → Prop) (a : α) : Quot α r
axiom Quot.lift (α β : Type) (r : α → α → Prop) (f : α → β)
    (h : (a b : α) → r a b → Eq β (f a) (f b)) (q : Quot α r) : β
axiom Quot.ind (α : Type) (r : α → α → Prop) (m : Quot α r → Prop)
    (h : (a : α) → m (Quot.mk α r a)) (q : Quot α r) : m q
-- The only genuine axiom: related elements have equal quotients.
axiom Quot.sound (α : Type) (r : α → α → Prop) (a b : α) (h : r a b) :
    Eq (Quot α r) (Quot.mk α r a) (Quot.mk α r b)

-- Basic arithmetic laws for the builtin Nat, derived by structural
-- induction.  The permutative ones (`Nat.add_comm`, `Nat.add_left_comm`)
-- rely on `simp`'s ordered rewriting, which normalises every AC
-- rearrangement automatically.
theorem Nat.add_zero {n : Nat} : Eq Nat (Nat.add n 0) n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [Nat.succ_add, ih]

theorem Nat.add_succ {n m : Nat} :
    Eq Nat (Nat.add n (Nat.succ m)) (Nat.succ (Nat.add n m)) := by
  induction n with
  | zero => simp [Nat.zero_add]
  | succ k ih => simp [Nat.succ_add, ih]

theorem Nat.add_assoc {a b c : Nat} :
    Eq Nat (Nat.add (Nat.add a b) c) (Nat.add a (Nat.add b c)) := by
  induction a with
  | zero => simp [Nat.zero_add]
  | succ k ih => simp [Nat.succ_add, ih]

theorem Nat.add_comm {n m : Nat} : Eq Nat (Nat.add n m) (Nat.add m n) := by
  induction n with
  | zero => simp [Nat.zero_add, Nat.add_zero]
  | succ k ih => simp [Nat.succ_add, ih, Nat.add_succ]

theorem Nat.add_left_comm {a b c : Nat} :
    Eq Nat (Nat.add a (Nat.add b c)) (Nat.add b (Nat.add a c)) := by
  induction a with
  | zero => simp [Nat.zero_add]
  | succ k ih => simp [Nat.succ_add, ih, Nat.add_succ]

theorem Nat.add_one {n : Nat} : Eq Nat (Nat.add n 1) (Nat.succ n) := by
  induction n with
  | zero => rfl
  | succ k ih => simp [Nat.succ_add, ih]

-- The laws of multiplication, derived the same way.  `Nat.mul_comm` and
-- `Nat.mul_assoc` are what a polynomial normaliser needs; the distributive
-- laws are what `ring` uses to expand products of sums.
theorem Nat.mul_zero {n : Nat} : Eq Nat (Nat.mul n 0) 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [Nat.succ_mul, ih, Nat.add_zero]

theorem Nat.mul_succ {n m : Nat} :
    Eq Nat (Nat.mul n (Nat.succ m)) (Nat.add (Nat.mul n m) n) := by
  induction n with
  | zero => simp [Nat.zero_mul]
  | succ k ih =>
    simp [Nat.succ_mul, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
      Nat.add_succ, Nat.add_one]

theorem Nat.mul_one {n : Nat} : Eq Nat (Nat.mul n 1) n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [Nat.succ_mul, ih, Nat.add_one]

theorem Nat.mul_comm {n m : Nat} : Eq Nat (Nat.mul n m) (Nat.mul m n) := by
  induction n with
  | zero => simp [Nat.zero_mul, Nat.mul_zero]
  | succ k ih => simp [Nat.succ_mul, Nat.mul_succ, ih]

theorem Nat.one_mul {n : Nat} : Eq Nat (Nat.mul 1 n) n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [Nat.mul_succ, ih, Nat.add_one]

theorem Nat.left_distrib {a b c : Nat} :
    Eq Nat (Nat.mul a (Nat.add b c)) (Nat.add (Nat.mul a b) (Nat.mul a c)) := by
  induction a with
  | zero => simp [Nat.zero_mul, Nat.zero_add]
  | succ k ih =>
    simp [Nat.succ_mul, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
      Nat.add_one]

theorem Nat.right_distrib {a b c : Nat} :
    Eq Nat (Nat.mul (Nat.add a b) c) (Nat.add (Nat.mul a c) (Nat.mul b c)) := by
  simp [Nat.mul_comm, Nat.left_distrib, Nat.add_comm]

theorem Nat.mul_assoc {a b c : Nat} :
    Eq Nat (Nat.mul (Nat.mul a b) c) (Nat.mul a (Nat.mul b c)) := by
  induction c with
  | zero => simp [Nat.mul_zero]
  | succ k ih => simp [Nat.mul_succ, ih, Nat.left_distrib, Nat.mul_zero]

theorem Nat.mul_left_comm {a b c : Nat} :
    Eq Nat (Nat.mul a (Nat.mul b c)) (Nat.mul b (Nat.mul a c)) :=
  Eq.trans Nat
    (Nat.mul a (Nat.mul b c))
    (Nat.mul (Nat.mul a b) c)
    (Nat.mul b (Nat.mul a c))
    (Eq.symm Nat (Nat.mul (Nat.mul a b) c) (Nat.mul a (Nat.mul b c)) Nat.mul_assoc)
    (Eq.trans Nat
      (Nat.mul (Nat.mul a b) c)
      (Nat.mul (Nat.mul b a) c)
      (Nat.mul b (Nat.mul a c))
      (congrArg Nat Nat (fun x => Nat.mul x c)
        (Nat.mul a b) (Nat.mul b a) Nat.mul_comm)
      Nat.mul_assoc)

-- Successor arithmetic and the basic no-confusion facts for Nat.  These are
-- derived, not assumed: `Nat.succ_ne_zero` uses the recursor into Prop to
-- build a predicate that is False at 0 and True at every successor.
theorem Nat.succ_ne_zero (n : Nat) : Not (Eq Nat (Nat.succ n) 0) :=
  fun h => Eq.rec Nat
    (fun m => Nat.recType (fun _ => Prop) False (fun _ _ => True) m)
    (Nat.succ n) 0 (fun p hp => hp) h

def Nat.pred (n : Nat) : Nat :=
  Nat.recType (fun _ => Nat) 0 (fun k _ => k) n

theorem Nat.succ_inj (n m : Nat) (h : Eq Nat (Nat.succ n) (Nat.succ m)) :
    Eq Nat n m :=
  congrArg Nat Nat Nat.pred (Nat.succ n) (Nat.succ m) h

theorem Nat.add_left_cancel (a : Nat) : (b c : Nat) →
    Eq Nat (Nat.add a b) (Nat.add a c) → Eq Nat b c := by
  induction a with
  | zero => intro b; intro c; intro h; exact Eq.trans Nat b (Nat.add 0 b) c
    (Eq.symm Nat (Nat.add 0 b) b Nat.zero_add)
    (Eq.trans Nat (Nat.add 0 b) (Nat.add 0 c) c h Nat.zero_add)
  | succ k ih => intro b; intro c; intro h; exact ih b c
    (Nat.succ_inj (Nat.add k b) (Nat.add k c)
      (by calc {
        Nat.succ (Nat.add k b) = Nat.add (Nat.succ k) b :=
          Eq.symm Nat (Nat.add (Nat.succ k) b) (Nat.succ (Nat.add k b)) Nat.succ_add,
        Nat.add (Nat.succ k) b = Nat.add (Nat.succ k) c := h,
        Nat.add (Nat.succ k) c = Nat.succ (Nat.add k c) := Nat.succ_add
      }))

theorem Nat.add_eq_zero (a : Nat) : (b : Nat) →
    Eq Nat (Nat.add a b) 0 → And (Eq Nat a 0) (Eq Nat b 0) := by
  induction a with
  | zero => intro b; intro h; exact And.intro (Eq Nat 0 0) (Eq Nat b 0)
    (Eq.refl Nat 0) (Eq.trans Nat b (Nat.add 0 b) 0
      (Eq.symm Nat (Nat.add 0 b) b Nat.zero_add) h)
  | succ k ih => intro b; intro h; exact False.elim
    (And (Eq Nat (Nat.succ k) 0) (Eq Nat b 0))
    (Nat.succ_ne_zero (Nat.add k b)
      (Eq.trans Nat (Nat.succ (Nat.add k b)) (Nat.add (Nat.succ k) b) 0
        (Eq.symm Nat (Nat.add (Nat.succ k) b) (Nat.succ (Nat.add k b))
          Nat.succ_add) h))

theorem Nat.add_succ_ne_self (a k : Nat) :
    Not (Eq Nat (Nat.add a (Nat.succ k)) a) := by
  induction a with
  | zero =>
    intro h;
    exact Nat.succ_ne_zero k
      (Eq.trans Nat (Nat.succ k) (Nat.add 0 (Nat.succ k)) 0
        (Eq.symm Nat (Nat.add 0 (Nat.succ k)) (Nat.succ k) Nat.zero_add) h)
  | succ b ih =>
    intro h;
    exact ih
      (Nat.succ_inj (Nat.add b (Nat.succ k)) b
        (Eq.trans Nat
          (Nat.succ (Nat.add b (Nat.succ k)))
          (Nat.add (Nat.succ b) (Nat.succ k))
          (Nat.succ b)
          (Eq.symm Nat (Nat.add (Nat.succ b) (Nat.succ k))
            (Nat.succ (Nat.add b (Nat.succ k))) Nat.succ_add)
          h))

-- A binary function on quotients: the curried double lift.  The inner lift
-- fixes the first representative and needs the second relation's
-- well-definedness; the outer lift needs the first relation's.  Both
-- reflexivity proofs are explicit arguments (for an equivalence relation
-- they are usually `rfl`-provable).
def Quot.lift₂ (α β γ : Type) (r : α → α → Prop) (s : β → β → Prop)
    (f : α → β → γ)
    (h : (a₁ a₂ : α) → (b₁ b₂ : β) → r a₁ a₂ → s b₁ b₂ →
        Eq γ (f a₁ b₁) (f a₂ b₂))
    (rr : (a : α) → r a a) (ss : (b : β) → s b b)
    (q₁ : Quot α r) (q₂ : Quot β s) : γ :=
  Quot.lift α γ r
    (fun a => Quot.lift β γ s (f a)
      (fun b₁ b₂ hs => h a a b₁ b₂ (rr a) hs)
      q₂)
    (fun a₁ a₂ hr =>
      Quot.ind β s
        (fun q => Eq γ
          (Quot.lift β γ s (f a₁) (fun b₁ b₂ hs => h a₁ a₁ b₁ b₂ (rr a₁) hs) q)
          (Quot.lift β γ s (f a₂) (fun b₁ b₂ hs => h a₂ a₂ b₁ b₂ (rr a₂) hs) q))
        (fun b => h a₁ a₂ b b hr (ss b))
        q₂)
    q₁
