-- The initial `ring` tactic normalizes Nat polynomial expressions using
-- the semiring laws from the prelude.

theorem nat_ring_distributes (x y z : Nat) :
    Nat.mul x (Nat.add y z) = Nat.add (Nat.mul x y) (Nat.mul x z) := by ring

theorem nat_ring_reorders_products (x y z : Nat) :
    Nat.mul x (Nat.add y z) = Nat.add (Nat.mul z x) (Nat.mul y x) := by ring

theorem nat_ring_expands_both_sides (x y z : Nat) :
    Nat.mul (Nat.add x y) (Nat.add z 1) =
      Nat.add (Nat.add (Nat.mul x z) x) (Nat.add (Nat.mul y z) y) := by ring
