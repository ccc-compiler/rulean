-- Orders on the naturals, as a type class.
--
-- The relation `≤` is defined existentially: `a ≤ b` holds when `b` is
-- reached from `a` by adding some number of successors.  That definition
-- needs no extra axioms, and the laws below are derived from the arithmetic
-- of the prelude.
--
-- The structures are *classes*: an `instance` registers a value of them, and
-- a theorem that takes the order as an implicit argument works for every
-- ordered type.

-- `a ≤ b` holds when `b = a + k` for some `k`.
def Nat.le (a b : Nat) : Prop :=
  Exists Nat (fun k => Eq Nat (Nat.add a k) b)

-- `a < b` holds when `b = a + (k + 1)` for some `k`.
def Nat.lt (a b : Nat) : Prop :=
  Exists Nat (fun k => Eq Nat (Nat.add a (Nat.succ k)) b)

theorem Nat.le_refl (a : Nat) : Nat.le a a :=
  Exists.intro Nat (fun k => Eq Nat (Nat.add a k) a) 0 Nat.add_zero

theorem Nat.le_zero (a : Nat) : Nat.le 0 a :=
  Exists.intro Nat (fun k => Eq Nat (Nat.add 0 k) a) a Nat.zero_add

theorem Nat.zero_lt_succ (n : Nat) : Nat.lt 0 (Nat.succ n) :=
  Exists.intro Nat (fun k => Eq Nat (Nat.add 0 (Nat.succ k)) (Nat.succ n))
    n Nat.zero_add

theorem Nat.lt_succ (a : Nat) : Nat.lt a (Nat.succ a) :=
  Exists.intro Nat (fun k => Eq Nat (Nat.add a (Nat.succ k)) (Nat.succ a))
    0 Nat.add_one

theorem Nat.le_succ (a : Nat) : Nat.le a (Nat.succ a) :=
  Exists.intro Nat (fun k => Eq Nat (Nat.add a k) (Nat.succ a)) 1 Nat.add_one

theorem Nat.le_trans (a b c : Nat) (h1 : Nat.le a b) (h2 : Nat.le b c) :
    Nat.le a c :=
  Exists.elim Nat (fun k => Eq Nat (Nat.add a k) b) (Nat.le a c) h1
    (fun k hk =>
      Exists.elim Nat (fun l => Eq Nat (Nat.add b l) c) (Nat.le a c) h2
        (fun l hl =>
          Exists.intro Nat (fun j => Eq Nat (Nat.add a j) c) (Nat.add k l)
            (by rw [← Nat.add_assoc]; rw [hk]; rw [hl])))

-- `a ≤ b` and `b ≤ a` force `a = b`: the two witnesses give
-- `a + (k + l) = a`, so `k + l = 0` and therefore `k = l = 0`.
theorem Nat.le_antisymm_witness (a b k l : Nat)
    (hk : Eq Nat (Nat.add a k) b) (hl : Eq Nat (Nat.add b l) a) : Eq Nat a b :=
  Eq.trans Nat a (Nat.add a 0) b
    (Eq.symm Nat (Nat.add a 0) a Nat.add_zero)
    (Eq.trans Nat (Nat.add a 0) (Nat.add a k) b
      (Eq.symm Nat (Nat.add a k) (Nat.add a 0)
        (congrArg Nat Nat (fun x => Nat.add a x) k 0
          (And.left (Eq Nat k 0) (Eq Nat l 0)
            (Nat.add_eq_zero k l
              (Nat.add_left_cancel a (Nat.add k l) 0
                (by calc {
                  Nat.add a (Nat.add k l) = Nat.add (Nat.add a k) l :=
                    Eq.symm Nat (Nat.add (Nat.add a k) l)
                      (Nat.add a (Nat.add k l)) Nat.add_assoc,
                  Nat.add (Nat.add a k) l = Nat.add b l :=
                    congrArg Nat Nat (fun x => Nat.add x l) (Nat.add a k) b hk,
                  Nat.add b l = a := hl,
                  a = Nat.add a 0 := Eq.symm Nat (Nat.add a 0) a Nat.add_zero
                })))))) hk)

theorem Nat.le_antisymm (a b : Nat) (h1 : Nat.le a b) (h2 : Nat.le b a) :
    Eq Nat a b :=
  Exists.elim Nat (fun k => Eq Nat (Nat.add a k) b) (Eq Nat a b) h1
    (fun k hk =>
      Exists.elim Nat (fun l => Eq Nat (Nat.add b l) a) (Eq Nat a b) h2
        (fun l hl => Nat.le_antisymm_witness a b k l hk hl))

theorem Nat.succ_le_succ (a b : Nat) (h : Nat.le a b) :
    Nat.le (Nat.succ a) (Nat.succ b) :=
  Exists.elim Nat (fun k => Eq Nat (Nat.add a k) b)
    (Nat.le (Nat.succ a) (Nat.succ b)) h
    (fun k hk =>
      Exists.intro Nat (fun j => Eq Nat (Nat.add (Nat.succ a) j) (Nat.succ b))
        k (by rw [Nat.succ_add]; rw [hk]))

theorem Nat.le_total (a : Nat) : (b : Nat) → Or (Nat.le a b) (Nat.le b a) := by
  induction a with
  | zero => intro b; exact Or.inl (Nat.le 0 b) (Nat.le b 0) (Nat.le_zero b)
  | succ k ih =>
    intro b;
    induction b with
    | zero => exact Or.inr (Nat.le (Nat.succ k) 0) (Nat.le 0 (Nat.succ k))
        (Nat.le_zero (Nat.succ k))
    | succ l ihl =>
      exact Or.elim (Nat.le k l) (Nat.le l k)
        (Or (Nat.le (Nat.succ k) (Nat.succ l))
          (Nat.le (Nat.succ l) (Nat.succ k))) (ih l)
        (fun h => Or.inl (Nat.le (Nat.succ k) (Nat.succ l))
          (Nat.le (Nat.succ l) (Nat.succ k)) (Nat.succ_le_succ k l h))
        (fun h => Or.inr (Nat.le (Nat.succ k) (Nat.succ l))
          (Nat.le (Nat.succ l) (Nat.succ k)) (Nat.succ_le_succ l k h))

-- `<` is irreflexive.
theorem Nat.lt_irrefl (a : Nat) : Not (Nat.lt a a) :=
  fun h => h False (fun k hk => Nat.add_succ_ne_self a k hk)

-- `<` is transitive.
theorem Nat.lt_trans (x y z : Nat) (h1 : Nat.lt x y) (h2 : Nat.lt y z) :
    Nat.lt x z :=
  Exists.elim Nat (fun k => Eq Nat (Nat.add x (Nat.succ k)) y) (Nat.lt x z) h1
    (fun k hk =>
      Exists.elim Nat (fun l => Eq Nat (Nat.add y (Nat.succ l)) z) (Nat.lt x z) h2
        (fun l hl =>
          Exists.intro Nat
            (fun j => Eq Nat (Nat.add x (Nat.succ j)) z)
            (Nat.add (Nat.succ k) l)
            (by rw [Nat.add_succ]; rw [← Nat.add_assoc]; rw [hk];
                rw [← hl]; rw [Nat.add_succ])))

theorem Nat.succ_lt_succ (a b : Nat) (h : Nat.lt a b) :
    Nat.lt (Nat.succ a) (Nat.succ b) :=
  Exists.elim Nat (fun k => Eq Nat (Nat.add a (Nat.succ k)) b)
    (Nat.lt (Nat.succ a) (Nat.succ b)) h
    (fun k hk =>
      Exists.intro Nat
        (fun j => Eq Nat (Nat.add (Nat.succ a) (Nat.succ j)) (Nat.succ b))
        k (by rw [Nat.succ_add]; rw [hk]))

theorem Nat.le_of_lt (a b : Nat) (h : Nat.lt a b) : Nat.le a b :=
  Exists.elim Nat (fun k => Eq Nat (Nat.add a (Nat.succ k)) b) (Nat.le a b) h
    (fun k hk =>
      Exists.intro Nat (fun j => Eq Nat (Nat.add a j) b) (Nat.succ k) hk)

theorem Nat.lt_of_le_of_lt (a b c : Nat) (h1 : Nat.le a b) (h2 : Nat.lt b c) :
    Nat.lt a c :=
  Exists.elim Nat (fun k => Eq Nat (Nat.add a k) b) (Nat.lt a c) h1
    (fun k hk =>
      Exists.elim Nat (fun l => Eq Nat (Nat.add b (Nat.succ l)) c) (Nat.lt a c) h2
        (fun l hl =>
          Exists.intro Nat
            (fun j => Eq Nat (Nat.add a (Nat.succ j)) c)
            (Nat.add k l)
            (by rw [Nat.add_succ]; rw [← Nat.add_assoc]; rw [hk];
                rw [← hl]; rw [Nat.add_succ])))

theorem Nat.lt_of_lt_of_le (a b c : Nat) (h1 : Nat.lt a b) (h2 : Nat.le b c) :
    Nat.lt a c :=
  Exists.elim Nat (fun k => Eq Nat (Nat.add a (Nat.succ k)) b) (Nat.lt a c) h1
    (fun k hk =>
      Exists.elim Nat (fun l => Eq Nat (Nat.add b l) c) (Nat.lt a c) h2
        (fun l hl =>
          Exists.intro Nat
            (fun j => Eq Nat (Nat.add a (Nat.succ j)) c)
            (Nat.add k l)
            (by rw [Nat.add_succ]; rw [← Nat.add_assoc]; rw [← Nat.succ_add];
                rw [← Nat.add_succ]; rw [hk]; rw [hl])))

theorem Nat.le_of_eq (a b : Nat) (h : Eq Nat a b) : Nat.le a b :=
  Exists.intro Nat (fun k => Eq Nat (Nat.add a k) b) 0
    (by rw [Nat.add_zero]; exact h)

theorem Nat.add_succ_ne_zero (a k : Nat) :
    Not (Eq Nat (Nat.add a (Nat.succ k)) 0) :=
  fun h => Nat.succ_ne_zero (Nat.add a k)
    (Eq.trans Nat (Nat.succ (Nat.add a k)) (Nat.add a (Nat.succ k)) 0
      (Eq.symm Nat (Nat.add a (Nat.succ k)) (Nat.succ (Nat.add a k)) Nat.add_succ) h)

theorem Nat.not_lt_zero (a : Nat) : Not (Nat.lt a 0) :=
  fun h => h False (fun k hk => Nat.add_succ_ne_zero a k hk)

-- The finite type: a natural number below a bound.
structure Fin (n : Nat) where {
  val : Nat,
  isLt : Nat.lt val n
}

def Fin.zero (n : Nat) : Fin (Nat.succ n) :=
  Fin.mk (Nat.succ n) 0 (Nat.zero_lt_succ n)

def Fin.last (n : Nat) : Fin (Nat.succ n) :=
  Fin.mk (Nat.succ n) n (Nat.lt_succ n)

def Fin.succ (n : Nat) (i : Fin n) : Fin (Nat.succ n) :=
  Fin.mk (Nat.succ n) (Nat.succ i.val) (Nat.succ_lt_succ i.val n i.isLt)

def Fin.ofNat (n : Nat) (k : Nat) (h : Nat.lt k n) : Fin n :=
  Fin.mk n k h

#eval Fin.val 3 (Fin.zero 2)
#eval Fin.val 3 (Fin.succ 2 (Fin.zero 1))
#eval Fin.val 3 (Fin.last 2)
#eval Fin.val 5 (Fin.ofNat 5 3 (Exists.intro Nat (fun k => Eq Nat (Nat.add 3 (Nat.succ k)) 5) 1 rfl))

theorem Fin.succ_ne_zero (n : Nat) (i : Fin n) :
    Not (Eq (Fin (Nat.succ n)) (Fin.succ n i) (Fin.zero n)) :=
  fun h => Nat.succ_ne_zero i.val
    (congrArg (Fin (Nat.succ n)) Nat (Fin.val (Nat.succ n))
      (Fin.succ n i) (Fin.zero n) h)

-- A preorder: `≤` is reflexive and transitive.
structure Preorder (α : Type) where {
  le : α → α → Prop,
  le_refl : (a : α) → le a a,
  le_trans : (a b c : α) → le a b → le b c → le a c
}

-- A partial order: a preorder that is also antisymmetric.
structure PartialOrder (α : Type) where {
  le : α → α → Prop,
  le_refl : (a : α) → le a a,
  le_trans : (a b c : α) → le a b → le b c → le a c,
  le_antisymm : (a b : α) → le a b → le b a → Eq α a b
}

-- A linear order is a partial order where every pair is comparable.
structure LinearOrder (α : Type) where {
  le : α → α → Prop,
  le_refl : (a : α) → le a a,
  le_trans : (a b c : α) → le a b → le b c → le a c,
  le_antisymm : (a b : α) → le a b → le b a → Eq α a b,
  le_total : (a b : α) → Or (le a b) (le b a)
}

-- A lattice carries greatest lower bounds and least upper bounds for pairs.
-- The order laws are stored with the structure because `extends` is not yet
-- part of the language.
structure Lattice (α : Type) where {
  le : α → α → Prop,
  le_refl : (a : α) → le a a,
  le_trans : (a b c : α) → le a b → le b c → le a c,
  le_antisymm : (a b : α) → le a b → le b a → Eq α a b,
  inf : α → α → α,
  sup : α → α → α,
  inf_le_left : (a b : α) → le (inf a b) a,
  inf_le_right : (a b : α) → le (inf a b) b,
  le_inf : (a b c : α) → le a b → le a c → le a (inf b c),
  le_sup_left : (a b : α) → le a (sup a b),
  le_sup_right : (a b : α) → le b (sup a b),
  sup_le : (a b c : α) → le a c → le b c → le (sup a b) c
}

theorem Lattice.inf_comm {α : Type} {L : Lattice α} (a b : α) :
    Eq α (L.inf a b) (L.inf b a) :=
  L.le_antisymm (L.inf a b) (L.inf b a)
    (L.le_inf (L.inf a b) b a (L.inf_le_right a b) (L.inf_le_left a b))
    (L.le_inf (L.inf b a) a b (L.inf_le_right b a) (L.inf_le_left b a))

theorem Lattice.sup_comm {α : Type} {L : Lattice α} (a b : α) :
    Eq α (L.sup a b) (L.sup b a) :=
  L.le_antisymm (L.sup a b) (L.sup b a)
    (L.sup_le a b (L.sup b a) (L.le_sup_right b a) (L.le_sup_left b a))
    (L.sup_le b a (L.sup a b) (L.le_sup_right a b) (L.le_sup_left a b))

theorem Lattice.inf_sup_left {α : Type} {L : Lattice α} (a b : α) :
    Eq α (L.inf a (L.sup a b)) a :=
  L.le_antisymm (L.inf a (L.sup a b)) a
    (L.inf_le_left a (L.sup a b))
    (L.le_inf a a (L.sup a b) (L.le_refl a) (L.le_sup_left a b))

theorem Lattice.sup_inf_left {α : Type} {L : Lattice α} (a b : α) :
    Eq α (L.sup a (L.inf a b)) a :=
  L.le_antisymm (L.sup a (L.inf a b)) a
    (L.sup_le a (L.inf a b) a (L.le_refl a) (L.inf_le_left a b))
    (L.le_sup_left a (L.inf a b))

theorem Lattice.inf_idem {α : Type} {L : Lattice α} (a : α) :
    Eq α (L.inf a a) a :=
  L.le_antisymm (L.inf a a) a (L.inf_le_left a a)
    (L.le_inf a a a (L.le_refl a) (L.le_refl a))

theorem Lattice.sup_idem {α : Type} {L : Lattice α} (a : α) :
    Eq α (L.sup a a) a :=
  L.le_antisymm (L.sup a a) a
    (L.sup_le a a a (L.le_refl a) (L.le_refl a))
    (L.le_sup_left a a)

theorem Lattice.inf_assoc {α : Type} {L : Lattice α} (a b c : α) :
    Eq α (L.inf (L.inf a b) c) (L.inf a (L.inf b c)) :=
  L.le_antisymm (L.inf (L.inf a b) c) (L.inf a (L.inf b c))
    (L.le_inf (L.inf (L.inf a b) c) a (L.inf b c)
      (L.le_trans (L.inf (L.inf a b) c) (L.inf a b) a
        (L.inf_le_left (L.inf a b) c) (L.inf_le_left a b))
      (L.le_inf (L.inf (L.inf a b) c) b c
        (L.le_trans (L.inf (L.inf a b) c) (L.inf a b) b
          (L.inf_le_left (L.inf a b) c) (L.inf_le_right a b))
        (L.inf_le_right (L.inf a b) c)))
    (L.le_inf (L.inf a (L.inf b c)) (L.inf a b) c
      (L.le_inf (L.inf a (L.inf b c)) a b
        (L.inf_le_left a (L.inf b c))
        (L.le_trans (L.inf a (L.inf b c)) (L.inf b c) b
          (L.inf_le_right a (L.inf b c)) (L.inf_le_left b c)))
      (L.le_trans (L.inf a (L.inf b c)) (L.inf b c) c
        (L.inf_le_right a (L.inf b c)) (L.inf_le_right b c)))

theorem Lattice.sup_assoc {α : Type} {L : Lattice α} (a b c : α) :
    Eq α (L.sup (L.sup a b) c) (L.sup a (L.sup b c)) :=
  L.le_antisymm (L.sup (L.sup a b) c) (L.sup a (L.sup b c))
    (L.sup_le (L.sup a b) c (L.sup a (L.sup b c))
      (L.sup_le a b (L.sup a (L.sup b c))
        (L.le_sup_left a (L.sup b c))
        (L.le_trans b (L.sup b c) (L.sup a (L.sup b c))
          (L.le_sup_left b c) (L.le_sup_right a (L.sup b c))))
      (L.le_trans c (L.sup b c) (L.sup a (L.sup b c))
        (L.le_sup_right b c) (L.le_sup_right a (L.sup b c))))
    (L.sup_le a (L.sup b c) (L.sup (L.sup a b) c)
      (L.le_trans a (L.sup a b) (L.sup (L.sup a b) c)
        (L.le_sup_left a b) (L.le_sup_left (L.sup a b) c))
      (L.sup_le b c (L.sup (L.sup a b) c)
        (L.le_trans b (L.sup a b) (L.sup (L.sup a b) c)
          (L.le_sup_right a b) (L.le_sup_left (L.sup a b) c))
        (L.le_sup_right (L.sup a b) c)))

-- The naturals are partially ordered by `Nat.le`.
instance NatPartialOrder : PartialOrder Nat :=
  PartialOrder.mk Nat Nat.le Nat.le_refl Nat.le_trans Nat.le_antisymm

-- The naturals are linearly ordered by `Nat.le`.
instance NatLinearOrder : LinearOrder Nat :=
  LinearOrder.mk Nat Nat.le Nat.le_refl Nat.le_trans Nat.le_antisymm Nat.le_total

theorem LinearOrder.le_total' {α : Type} {P : LinearOrder α} (a b : α) :
    Or (P.le a b) (P.le b a) :=
  P.le_total a b

-- The preorder of a partial order.
theorem PartialOrder.toPreorder {α : Type} (P : PartialOrder α) : Preorder α :=
  Preorder.mk α P.le P.le_refl P.le_trans

-- Reflexivity, for any ordered type.
theorem Preorder.le_refl' {α : Type} {P : Preorder α} (a : α) : P.le a a :=
  P.le_refl a

-- Transitivity, for any ordered type.
theorem Preorder.le_trans' {α : Type} {P : Preorder α} (a b c : α)
    (h1 : P.le a b) (h2 : P.le b c) : P.le a c :=
  P.le_trans a b c h1 h2

-- Antisymmetry, for any partially ordered type.
theorem PartialOrder.le_antisymm' {α : Type} {P : PartialOrder α} (a b : α)
    (h1 : P.le a b) (h2 : P.le b a) : Eq α a b :=
  P.le_antisymm a b h1 h2

-- The strict order induced by a preorder: `a < b` is `a ≤ b` but not
-- `b ≤ a`.
def Lt {α : Type} (P : Preorder α) (a b : α) : Prop :=
  And (P.le a b) (Not (P.le b a))

-- The strict order is irreflexive in every preorder.
theorem Preorder.lt_irrefl {α : Type} {P : Preorder α} (a : α) : Not (Lt P a a) :=
  fun h => And.right (P.le a a) (Not (P.le a a)) h
    (And.left (P.le a a) (Not (P.le a a)) h)

theorem Lt.transitive {α : Type} (le : α → α → Prop)
    (trans : (a b c : α) → le a b → le b c → le a c) (a b c : α)
    (h1 : And (le a b) (Not (le b a)))
    (h2 : And (le b c) (Not (le c b))) : And (le a c) (Not (le c a)) :=
  And.intro (le a c) (Not (le c a))
    (trans a b c (And.left (le a b) (Not (le b a)) h1)
      (And.left (le b c) (Not (le c b)) h2))
    (fun hca => And.right (le b c) (Not (le c b)) h2
      (trans c a b hca (And.left (le a b) (Not (le b a)) h1)))

-- The strict order is transitive in every preorder.
theorem Preorder.lt_trans {α : Type} {P : Preorder α} (a b c : α)
    (h1 : Lt P a b) (h2 : Lt P b c) : Lt P a c :=
  Lt.transitive P.le P.le_trans a b c h1 h2
