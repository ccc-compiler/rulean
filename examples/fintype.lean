-- A first finite-type interface: a type paired with an enumeration.
-- This first step bundles an enumeration and computes its length. The
-- the completeness and duplicate-free proofs are kept as separate theorems
-- until proof-valued dependent fields can be packaged safely in Fintype.

def List.length {α : Type} (xs : List α) : Nat :=
  match xs with
  | nil => 0
  | cons x ys => Nat.succ (List.length ys)

def List.Mem {α : Type} (x : α) (xs : List α) : Prop :=
  match xs with
  | nil => False
  | cons y ys => Or (Eq α x y) (List.Mem x ys)

def List.Nodup {α : Type} (xs : List α) : Prop :=
  match xs with
  | nil => True
  | cons x ys => And (Not (List.Mem x ys)) (List.Nodup ys)

structure Fintype (α : Type) where {
  elements : List α
}

def Fintype.card {α : Type} (F : Fintype α) : Nat :=
  List.length F.elements

def Bool.elements : List Bool :=
  List.cons Bool Bool.true (List.cons Bool Bool.false (List.nil Bool))

def Bool.toNat (b : Bool) : Nat :=
  match b with
  | Bool.true => 0
  | Bool.false => 1

theorem Bool.true_ne_false : Not (Eq Bool Bool.true Bool.false) :=
  fun h => Nat.succ_ne_zero 0
    (Eq.symm Nat 0 1
      (congrArg Bool Nat Bool.toNat Bool.true Bool.false h))

theorem Bool.elements_nodup : List.Nodup Bool.elements :=
  And.intro
    (Not (List.Mem Bool.true
      (List.cons Bool Bool.false (List.nil Bool))))
    (List.Nodup (List.cons Bool Bool.false (List.nil Bool)))
    (fun h => Or.elim (Eq Bool Bool.true Bool.false) False False h
      Bool.true_ne_false (fun hf => hf))
    (And.intro (Not (List.Mem Bool.false (List.nil Bool)))
      (List.Nodup (List.nil Bool))
      (fun hf => hf)
      (fun p hp => hp))

theorem Bool.elements_complete (b : Bool) : List.Mem b Bool.elements :=
  by induction b with
  | true => exact Or.inl (Eq Bool Bool.true Bool.true)
      (List.Mem Bool.true (List.cons Bool Bool.false (List.nil Bool)))
      (Eq.refl Bool Bool.true)
  | false => exact Or.inr (Eq Bool Bool.false Bool.true)
      (List.Mem Bool.false (List.cons Bool Bool.false (List.nil Bool)))
      (Or.inl (Eq Bool Bool.false Bool.false) False
        (Eq.refl Bool Bool.false))

instance BoolFintype : Fintype Bool :=
  Fintype.mk Bool Bool.elements

#eval Fintype.card BoolFintype
#eval Bool.toNat Bool.true
#eval Bool.toNat Bool.false

theorem Bool.card_eq_two : Eq Nat (Fintype.card BoolFintype) 2 := rfl
