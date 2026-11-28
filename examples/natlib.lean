-- Arithmetic on the builtin Nat, built from Nat.rec and the defining
-- equations of addition and multiplication (the builtin ops only compute on
-- literals, so zero_add / succ_add / zero_mul / succ_mul are axioms;
-- everything below is derived).
--
-- Nat.rec / Nat.recType reduce on literal scrutinees, and the induction
-- tactic compiles to them, so theorems about Nat can be proved by
-- structural induction.  `simp` uses ordered rewriting, so the permutative
-- rules (`add_comm`, `add_left_comm`) terminate and normalise to the AC
-- form: each induction case collapses to a single `simp`.

theorem add_zero {n : Nat} : Eq Nat (Nat.add n 0) n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [Nat.succ_add, ih]

theorem add_succ {n m : Nat} :
    Eq Nat (Nat.add n (Nat.succ m)) (Nat.succ (Nat.add n m)) := by
  induction n with
  | zero => simp [Nat.zero_add]
  | succ k ih => simp [Nat.succ_add, ih]

theorem add_comm {n m : Nat} :
    Eq Nat (Nat.add n m) (Nat.add m n) := by
  induction n with
  | zero => simp [Nat.zero_add, add_zero]
  | succ k ih => simp [Nat.succ_add, ih, add_succ]

#eval Nat.recType (fun n => Nat) 0 (fun n ih => Nat.add (Nat.succ ih) 0) 3

theorem add_assoc {a b c : Nat} :
    Eq Nat (Nat.add (Nat.add a b) c) (Nat.add a (Nat.add b c)) := by
  induction a with
  | zero => simp [Nat.zero_add]
  | succ k ih => simp [Nat.succ_add, ih]

theorem add_left_comm {a b c : Nat} :
    Eq Nat (Nat.add a (Nat.add b c)) (Nat.add b (Nat.add a c)) := by
  induction a with
  | zero => simp [Nat.zero_add]
  | succ k ih => simp [Nat.succ_add, ih, add_succ]

theorem mul_zero {n : Nat} : Eq Nat (Nat.mul n 0) 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [Nat.succ_mul, ih]

theorem mul_succ {n m : Nat} :
    Eq Nat (Nat.mul n (Nat.succ m)) (Nat.add (Nat.mul n m) n) := by
  induction n with
  | zero => simp [Nat.zero_mul]
  | succ k ih => simp [Nat.succ_mul, ih, add_assoc, add_comm, add_left_comm, add_succ]

theorem mul_comm {n m : Nat} :
    Eq Nat (Nat.mul n m) (Nat.mul m n) := by
  induction n with
  | zero => simp [Nat.zero_mul, mul_zero]
  | succ k ih => simp [Nat.succ_mul, mul_succ, ih]

-- A four-term rearrangement: previously a `calc` chain of `congrArg` steps,
-- now one AC-normalising `simp`.
theorem add4_swap (a b c d : Nat) :
    Eq Nat (Nat.add (Nat.add a b) (Nat.add c d))
           (Nat.add (Nat.add a c) (Nat.add b d)) := by
  simp [add_assoc, add_comm, add_left_comm]
