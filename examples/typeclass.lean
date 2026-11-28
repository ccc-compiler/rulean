-- Typeclasses: instance search.
--
-- A class is a structure, an `instance` is a registered constant of that
-- class, and an implicit argument whose type is a class is an *obligation*:
-- the elaborator searches the instance table for an instance that fits, and
-- uses it.
--
-- The class parameter must be implicit, so that it is still a metavariable
-- when the search runs and the instance can be chosen by unification.

structure Monoid (α : Type) where {
  mempty : α,
  mappend : α → α → α,
  mappend_assoc : (a b c : α) →
    Eq α (mappend (mappend a b) c) (mappend a (mappend b c)),
  mappend_empty : (a : α) → Eq α (mappend mempty a) a
}

instance NatMonoid : Monoid Nat :=
  Monoid.mk Nat 0 (fun a b => Nat.add a b)
    (fun a b c => Nat.add_assoc)
    (fun a => Nat.zero_add)

-- The class instance is a parameter of the theorem...
theorem mappend_empty {α : Type} {M : Monoid α} (a : α) :
    Eq α (Monoid.mappend α M (Monoid.mempty α M) a) a :=
  Monoid.mappend_empty α M a

theorem mappend_assoc {α : Type} {M : Monoid α} (a b c : α) :
    Eq α
      (Monoid.mappend α M (Monoid.mappend α M a b) c)
      (Monoid.mappend α M a (Monoid.mappend α M b c)) :=
  Monoid.mappend_assoc α M a b c

-- ...and at the use site it is synthesised: no instance is named.
example (a : Nat) :
    Eq Nat (Monoid.mappend Nat NatMonoid (Monoid.mempty Nat NatMonoid) a) a :=
  mappend_empty a

-- The class operations compute on the instance.
example (a b : Nat) :
    Eq Nat (Monoid.mappend Nat NatMonoid a b) (Nat.add a b) := rfl

#eval Monoid.mempty Nat NatMonoid
#eval Monoid.mappend Nat NatMonoid 3 4
