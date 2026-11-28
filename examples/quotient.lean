-- Quotient types: the integers as a quotient of pairs of naturals.
--
-- A pair (a, b) represents the integer a - b; two pairs represent the same
-- integer when a + b' = b + a'.  `Quot.sound` relates representatives,
-- `Quot.lift` defines functions on the quotient, and `Quot.mk` reduces
-- definitionally.

structure Pair (α β : Type) where {
  fst : α,
  snd : β
}

def intRel (p q : Pair Nat Nat) : Prop :=
  Eq Nat
    (Nat.add (Pair.fst Nat Nat p) (Pair.snd Nat Nat q))
    (Nat.add (Pair.snd Nat Nat p) (Pair.fst Nat Nat q))

def Int : Type := Quot (Pair Nat Nat) intRel

def intOf (a b : Nat) : Int :=
  Quot.mk (Pair Nat Nat) intRel (Pair.mk Nat Nat a b)

-- (1, 2) and (2, 3) both represent -1: 1 + 3 = 2 + 2.
theorem int_one_two_eq_two_three :
    Eq Int (intOf 1 2) (intOf 2 3) :=
  Quot.sound (Pair Nat Nat) intRel
    (Pair.mk Nat Nat 1 2) (Pair.mk Nat Nat 2 3)
    (Eq.refl Nat (Nat.add 1 3))

-- (0, 0) and (1, 1) both represent 0.
theorem int_zero_eq :
    Eq Int (intOf 0 0) (intOf 1 1) :=
  Quot.sound (Pair Nat Nat) intRel
    (Pair.mk Nat Nat 0 0) (Pair.mk Nat Nat 1 1)
    (Eq.refl Nat (Nat.add 0 1))

-- The representative swap (a, b) ↦ (b, a) respects the relation.
def intSwap (p : Pair Nat Nat) : Pair Nat Nat :=
  Pair.mk Nat Nat (Pair.snd Nat Nat p) (Pair.fst Nat Nat p)

theorem intSwap_respects (p q : Pair Nat Nat) (h : intRel p q) :
    intRel (intSwap p) (intSwap q) :=
  Eq.symm Nat
    (Nat.add (Pair.fst Nat Nat p) (Pair.snd Nat Nat q))
    (Nat.add (Pair.snd Nat Nat p) (Pair.fst Nat Nat q))
    h

-- Negation on the integers, defined by lifting the representative swap.
def intNeg (x : Int) : Int :=
  Quot.lift (Pair Nat Nat) Int intRel
    (fun p => intOf (Pair.snd Nat Nat p) (Pair.fst Nat Nat p))
    (fun p q h =>
      Quot.sound (Pair Nat Nat) intRel (intSwap p) (intSwap q)
        (intSwap_respects p q h))
    x

-- Lifting is computational: it reduces on Quot.mk.
#eval intNeg (intOf 3 5)

-- Representative-wise addition; adding pairs componentwise.
def intAddF (p q : Pair Nat Nat) : Pair Nat Nat :=
  Pair.mk Nat Nat
    (Nat.add (Pair.fst Nat Nat p) (Pair.fst Nat Nat q))
    (Nat.add (Pair.snd Nat Nat p) (Pair.snd Nat Nat q))

-- intRel is reflexive (an instance of commutativity).
theorem intRel_refl (p : Pair Nat Nat) : intRel p p := by
  rw [Nat.add_comm]

-- Explicit-argument helpers (the prelude laws have implicit binders, which
-- cannot be applied positionally).
theorem addAssoc (a b c : Nat) :
    Eq Nat (Nat.add (Nat.add a b) c) (Nat.add a (Nat.add b c)) := Nat.add_assoc
theorem addLeftComm (a b c : Nat) :
    Eq Nat (Nat.add a (Nat.add b c)) (Nat.add b (Nat.add a c)) :=
  Nat.add_left_comm

-- Addition respects the relation: a four-term AC rearrangement, spelled out
-- as a calc chain (with compound atoms, simp's AC rules can cycle; see the
-- roadmap's ordered-rewriting notes).
theorem intAdd_respects (p p' q q' : Pair Nat Nat)
    (h : intRel p p') (h' : intRel q q') :
    intRel (intAddF p q) (intAddF p' q') := by
  calc {
    Pair.fst Nat Nat p + Pair.fst Nat Nat q
        + (Pair.snd Nat Nat p' + Pair.snd Nat Nat q') =
      Pair.fst Nat Nat p
        + (Pair.fst Nat Nat q + (Pair.snd Nat Nat p' + Pair.snd Nat Nat q')) :=
      addAssoc (Pair.fst Nat Nat p) (Pair.fst Nat Nat q)
        (Pair.snd Nat Nat p' + Pair.snd Nat Nat q'),
    Pair.fst Nat Nat p
        + (Pair.fst Nat Nat q + (Pair.snd Nat Nat p' + Pair.snd Nat Nat q')) =
      Pair.fst Nat Nat p
        + (Pair.snd Nat Nat p' + (Pair.fst Nat Nat q + Pair.snd Nat Nat q')) :=
      congrArg Nat Nat (fun x => Pair.fst Nat Nat p + x)
        (Pair.fst Nat Nat q + (Pair.snd Nat Nat p' + Pair.snd Nat Nat q'))
        (Pair.snd Nat Nat p' + (Pair.fst Nat Nat q + Pair.snd Nat Nat q'))
        (addLeftComm (Pair.fst Nat Nat q) (Pair.snd Nat Nat p')
          (Pair.snd Nat Nat q')),
    Pair.fst Nat Nat p
        + (Pair.snd Nat Nat p' + (Pair.fst Nat Nat q + Pair.snd Nat Nat q')) =
      (Pair.fst Nat Nat p + Pair.snd Nat Nat p')
        + (Pair.fst Nat Nat q + Pair.snd Nat Nat q') :=
      Eq.symm Nat _ _
        (addAssoc (Pair.fst Nat Nat p) (Pair.snd Nat Nat p')
          (Pair.fst Nat Nat q + Pair.snd Nat Nat q')),
    (Pair.fst Nat Nat p + Pair.snd Nat Nat p')
        + (Pair.fst Nat Nat q + Pair.snd Nat Nat q') =
      (Pair.snd Nat Nat p + Pair.fst Nat Nat p')
        + (Pair.fst Nat Nat q + Pair.snd Nat Nat q') :=
      congrArg Nat Nat
        (fun x => x + (Pair.fst Nat Nat q + Pair.snd Nat Nat q'))
        (Pair.fst Nat Nat p + Pair.snd Nat Nat p')
        (Pair.snd Nat Nat p + Pair.fst Nat Nat p') h,
    (Pair.snd Nat Nat p + Pair.fst Nat Nat p')
        + (Pair.fst Nat Nat q + Pair.snd Nat Nat q') =
      (Pair.snd Nat Nat p + Pair.fst Nat Nat p')
        + (Pair.snd Nat Nat q + Pair.fst Nat Nat q') :=
      congrArg Nat Nat
        (fun x => Pair.snd Nat Nat p + Pair.fst Nat Nat p' + x)
        (Pair.fst Nat Nat q + Pair.snd Nat Nat q')
        (Pair.snd Nat Nat q + Pair.fst Nat Nat q') h',
    (Pair.snd Nat Nat p + Pair.fst Nat Nat p')
        + (Pair.snd Nat Nat q + Pair.fst Nat Nat q') =
      Pair.snd Nat Nat p
        + (Pair.fst Nat Nat p' + (Pair.snd Nat Nat q + Pair.fst Nat Nat q')) :=
      addAssoc (Pair.snd Nat Nat p) (Pair.fst Nat Nat p')
        (Pair.snd Nat Nat q + Pair.fst Nat Nat q'),
    Pair.snd Nat Nat p
        + (Pair.fst Nat Nat p' + (Pair.snd Nat Nat q + Pair.fst Nat Nat q')) =
      Pair.snd Nat Nat p
        + (Pair.snd Nat Nat q + (Pair.fst Nat Nat p' + Pair.fst Nat Nat q')) :=
      congrArg Nat Nat (fun x => Pair.snd Nat Nat p + x)
        (Pair.fst Nat Nat p' + (Pair.snd Nat Nat q + Pair.fst Nat Nat q'))
        (Pair.snd Nat Nat q + (Pair.fst Nat Nat p' + Pair.fst Nat Nat q'))
        (addLeftComm (Pair.fst Nat Nat p') (Pair.snd Nat Nat q)
          (Pair.fst Nat Nat q')),
    Pair.snd Nat Nat p
        + (Pair.snd Nat Nat q + (Pair.fst Nat Nat p' + Pair.fst Nat Nat q')) =
      (Pair.snd Nat Nat p + Pair.snd Nat Nat q)
        + (Pair.fst Nat Nat p' + Pair.fst Nat Nat q') :=
      Eq.symm Nat _ _
        (addAssoc (Pair.snd Nat Nat p) (Pair.snd Nat Nat q)
          (Pair.fst Nat Nat p' + Pair.fst Nat Nat q'))
  }

-- The pair-valued constructor, and the mk-valued respect theorem:
-- related representatives give equal integers (`Quot.sound` turns the
-- representative-level respect into the quotient).
def intOfP (p : Pair Nat Nat) : Int := Quot.mk (Pair Nat Nat) intRel p

theorem intAdd_respects_mk (p p' q q' : Pair Nat Nat)
    (h : intRel p p') (h' : intRel q q') :
    Eq Int (intOfP (intAddF p q)) (intOfP (intAddF p' q')) :=
  Quot.sound (Pair Nat Nat) intRel (intAddF p q) (intAddF p' q')
    (intAdd_respects p p' q q' h h')

-- Addition on the integers, as a binary function on the quotient:
-- the curried double lift `Quot.lift₂`.
def intAdd (x y : Int) : Int :=
  Quot.lift₂ (Pair Nat Nat) (Pair Nat Nat) Int
    intRel intRel
    (fun p q => intOfP (intAddF p q))
    intAdd_respects_mk
    intRel_refl intRel_refl
    x y

-- Addition computes on representatives: (2,3) + (3,5) = (5,8).
example : Eq Int (intAdd (intOf 2 3) (intOf 3 5)) (intOf 5 8) := rfl

-- Well-definedness end-to-end: (1,2) and (2,3) represent the same integer,
-- so adding (3,5) to either gives the same result.
theorem intAdd_well_defined :
    Eq Int (intAdd (intOf 1 2) (intOf 3 5)) (intAdd (intOf 2 3) (intOf 3 5)) :=
  congrArg Int Int
    (fun x => intAdd x (intOf 3 5))
    (intOf 1 2) (intOf 2 3)
    int_one_two_eq_two_three

#eval intAdd (intOf 2 3) (intOf 3 5)
-- Pair congruence: equal components give equal pairs (via eta).

theorem pairCong (α β : Type) (A B : Pair α β)
    (hf : Eq α (Pair.fst α β A) (Pair.fst α β B))
    (hs : Eq β (Pair.snd α β A) (Pair.snd α β B)) :
    Eq (Pair α β) A B :=
  Eq.trans (Pair α β) A
    (Pair.mk α β (Pair.fst α β A) (Pair.snd α β A)) B
    (Eq.symm (Pair α β) (Pair.mk α β (Pair.fst α β A) (Pair.snd α β A)) A
      (Pair.eta α β A))
    (Eq.trans (Pair α β) (Pair.mk α β (Pair.fst α β A) (Pair.snd α β A))
      (Pair.mk α β (Pair.fst α β B) (Pair.snd α β A)) B
      (congrArg α (Pair α β)
        (fun x => Pair.mk α β x (Pair.snd α β A))
        (Pair.fst α β A) (Pair.fst α β B) hf)
      (Eq.trans (Pair α β) (Pair.mk α β (Pair.fst α β B) (Pair.snd α β A))
        (Pair.mk α β (Pair.fst α β B) (Pair.snd α β B)) B
        (congrArg β (Pair α β)
          (fun x => Pair.mk α β (Pair.fst α β B) x)
          (Pair.snd α β A) (Pair.snd α β B) hs)
        (Pair.eta α β B)))

-- More explicit-argument helpers for the prelude's implicit-binder laws.
theorem addComm (a b : Nat) : Eq Nat (Nat.add a b) (Nat.add b a) := Nat.add_comm
theorem addZero (a : Nat) : Eq Nat (Nat.add a 0) a := Nat.add_zero
theorem zeroAdd (a : Nat) : Eq Nat (Nat.add 0 a) a := Nat.zero_add

-- mk-level computation lemmas: everything reduces on constructors
theorem intAdd_comm_mk (p q : Pair Nat Nat) :
    Eq Int (intAdd (intOfP p) (intOfP q)) (intAdd (intOfP q) (intOfP p)) :=
  congrArg (Pair Nat Nat) Int intOfP (intAddF p q) (intAddF q p)
    (pairCong Nat Nat (intAddF p q) (intAddF q p)
      (addComm (Pair.fst Nat Nat p) (Pair.fst Nat Nat q))
      (addComm (Pair.snd Nat Nat p) (Pair.snd Nat Nat q)))

theorem intAdd_assoc_mk (p q r : Pair Nat Nat) :
    Eq Int (intAdd (intAdd (intOfP p) (intOfP q)) (intOfP r))
           (intAdd (intOfP p) (intAdd (intOfP q) (intOfP r))) :=
  congrArg (Pair Nat Nat) Int intOfP (intAddF (intAddF p q) r) (intAddF p (intAddF q r))
    (pairCong Nat Nat (intAddF (intAddF p q) r) (intAddF p (intAddF q r))
      (addAssoc (Pair.fst Nat Nat p) (Pair.fst Nat Nat q) (Pair.fst Nat Nat r))
      (addAssoc (Pair.snd Nat Nat p) (Pair.snd Nat Nat q) (Pair.snd Nat Nat r)))

theorem intAdd_zero_mk (p : Pair Nat Nat) :
    Eq Int (intAdd (intOfP p) (intOf 0 0)) (intOfP p) :=
  congrArg (Pair Nat Nat) Int intOfP (intAddF p (Pair.mk Nat Nat 0 0)) p
    (pairCong Nat Nat (intAddF p (Pair.mk Nat Nat 0 0)) p
      (addZero (Pair.fst Nat Nat p))
      (addZero (Pair.snd Nat Nat p)))

theorem zero_intAdd_mk (p : Pair Nat Nat) :
    Eq Int (intAdd (intOf 0 0) (intOfP p)) (intOfP p) :=
  congrArg (Pair Nat Nat) Int intOfP (intAddF (Pair.mk Nat Nat 0 0) p) p
    (pairCong Nat Nat (intAddF (Pair.mk Nat Nat 0 0) p) p
      (zeroAdd (Pair.fst Nat Nat p))
      (zeroAdd (Pair.snd Nat Nat p)))

theorem intNeg_intNeg_mk (p : Pair Nat Nat) :
    Eq Int (intNeg (intNeg (intOfP p))) (intOfP p) :=
  congrArg (Pair Nat Nat) Int intOfP (intSwap (intSwap p)) p
    (Pair.eta Nat Nat p)

theorem intNeg_intAdd_mk (p q : Pair Nat Nat) :
    Eq Int (intNeg (intAdd (intOfP p) (intOfP q)))
           (intAdd (intNeg (intOfP p)) (intNeg (intOfP q))) := rfl

theorem intAdd_right_neg_mk (p : Pair Nat Nat) :
    Eq Int (intAdd (intOfP p) (intNeg (intOfP p))) (intOf 0 0) :=
  Quot.sound (Pair Nat Nat) intRel (intAddF p (intSwap p)) (Pair.mk Nat Nat 0 0)
    (by rw [Nat.add_zero]; rw [Nat.add_zero]; rw [Nat.add_comm])

-- the general laws, by induction on the quotients
theorem intAdd_comm (x y : Int) : Eq Int (intAdd x y) (intAdd y x) :=
  Quot.ind (Pair Nat Nat) intRel
    (fun w => Eq Int (intAdd w y) (intAdd y w))
    (fun p =>
      Quot.ind (Pair Nat Nat) intRel
        (fun v => Eq Int (intAdd (intOfP p) v) (intAdd v (intOfP p)))
        (fun q => intAdd_comm_mk p q)
        y)
    x

theorem intAdd_assoc (x y z : Int) :
    Eq Int (intAdd (intAdd x y) z) (intAdd x (intAdd y z)) :=
  Quot.ind (Pair Nat Nat) intRel
    (fun w => Eq Int (intAdd (intAdd w y) z) (intAdd w (intAdd y z)))
    (fun p =>
      Quot.ind (Pair Nat Nat) intRel
        (fun v =>
          Eq Int (intAdd (intAdd (intOfP p) v) z)
                 (intAdd (intOfP p) (intAdd v z)))
        (fun q =>
          Quot.ind (Pair Nat Nat) intRel
            (fun u =>
              Eq Int (intAdd (intAdd (intOfP p) (intOfP q)) u)
                     (intAdd (intOfP p) (intAdd (intOfP q) u)))
            (fun r => intAdd_assoc_mk p q r)
            z)
        y)
    x

theorem intAdd_zero (x : Int) : Eq Int (intAdd x (intOf 0 0)) x :=
  Quot.ind (Pair Nat Nat) intRel
    (fun w => Eq Int (intAdd w (intOf 0 0)) w)
    intAdd_zero_mk
    x

theorem zero_intAdd (x : Int) : Eq Int (intAdd (intOf 0 0) x) x :=
  Quot.ind (Pair Nat Nat) intRel
    (fun w => Eq Int (intAdd (intOf 0 0) w) w)
    zero_intAdd_mk
    x

theorem intNeg_intNeg (x : Int) : Eq Int (intNeg (intNeg x)) x :=
  Quot.ind (Pair Nat Nat) intRel
    (fun w => Eq Int (intNeg (intNeg w)) w)
    intNeg_intNeg_mk
    x

theorem intNeg_intAdd (x y : Int) :
    Eq Int (intNeg (intAdd x y)) (intAdd (intNeg x) (intNeg y)) :=
  Quot.ind (Pair Nat Nat) intRel
    (fun w => Eq Int (intNeg (intAdd w y)) (intAdd (intNeg w) (intNeg y)))
    (fun p =>
      Quot.ind (Pair Nat Nat) intRel
        (fun v =>
          Eq Int (intNeg (intAdd (intOfP p) v))
                 (intAdd (intNeg (intOfP p)) (intNeg v)))
        (fun q => intNeg_intAdd_mk p q)
        y)
    x

theorem intAdd_right_neg (x : Int) : Eq Int (intAdd x (intNeg x)) (intOf 0 0) :=
  Quot.ind (Pair Nat Nat) intRel
    (fun w => Eq Int (intAdd w (intNeg w)) (intOf 0 0))
    intAdd_right_neg_mk
    x

theorem intNeg_zero : Eq Int (intNeg (intOf 0 0)) (intOf 0 0) := rfl

#eval intAdd (intOf 2 3) (intNeg (intOf 2 3))
#eval intAdd (intAdd (intOf 1 2) (intOf 3 5)) (intOf 4 7)
