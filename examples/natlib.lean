-- Arithmetic on the builtin Nat, built from Nat.rec and two defining
-- equations of addition (the builtin op only computes on literals, so
-- zero_add and succ_add are axioms; everything below is derived).
--
-- Nat.rec / Nat.recType reduce on literal scrutinees, and the induction
-- tactic compiles to them, so theorems about Nat can be proved by
-- structural induction with rewriting.

theorem Nat.add_zero {n : Nat} : Eq Nat (Nat.add n 0) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Nat.succ_add];
    rw [ih]

theorem Nat.add_succ {n m : Nat} :
    Eq Nat (Nat.add n (Nat.succ m)) (Nat.succ (Nat.add n m)) := by
  induction n with
  | zero =>
    rw [Nat.zero_add];
    rw [Nat.zero_add]
  | succ k ih =>
    rw [Nat.succ_add];
    rw [ih];
    rw [Nat.succ_add]

theorem Nat.add_comm {n m : Nat} :
    Eq Nat (Nat.add n m) (Nat.add m n) := by
  induction n with
  | zero =>
    rw [Nat.zero_add];
    rw [Nat.add_zero]
  | succ k ih =>
    rw [Nat.succ_add];
    rw [ih];
    rw [Nat.add_succ]

#eval Nat.recType (fun n => Nat) 0 (fun n ih => Nat.add (Nat.succ ih) 0) 3
