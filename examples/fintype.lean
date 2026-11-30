-- A first finite-type interface: a type paired with an enumeration.
-- This first step only bundles an enumeration and computes its length.
-- Completeness and duplicate-freedom need Bool elimination/no-confusion
-- support before they can be proved for this enumeration.

structure Fintype (α : Type) where {
  elements : List α
}

def List.length {α : Type} (xs : List α) : Nat :=
  match xs with
  | nil => 0
  | cons x ys => Nat.succ (List.length ys)

def List.Mem {α : Type} (x : α) (xs : List α) : Prop :=
  match xs with
  | nil => False
  | cons y ys => Or (Eq α x y) (List.Mem x ys)

def Fintype.card {α : Type} (F : Fintype α) : Nat :=
  List.length F.elements

def Bool.elements : List Bool :=
  List.cons Bool Bool.true (List.cons Bool Bool.false (List.nil Bool))

instance BoolFintype : Fintype Bool := Fintype.mk Bool Bool.elements

#eval Fintype.card BoolFintype

theorem Bool.card_eq_two : Eq Nat (Fintype.card BoolFintype) 2 := rfl
