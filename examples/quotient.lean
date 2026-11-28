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
