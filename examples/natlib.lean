-- Arithmetic on the builtin Nat, built from Nat.rec and the defining
-- equations of addition and multiplication (the builtin ops only compute on
-- literals, so zero_add / succ_add / zero_mul / succ_mul are axioms;
-- everything below is derived).
--
-- Nat.rec / Nat.recType reduce on literal scrutinees, and the induction
-- tactic compiles to them, so theorems about Nat can be proved by
-- structural induction with rewriting.

theorem add_zero {n : Nat} : Eq Nat (Nat.add n 0) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Nat.succ_add];
    rw [ih]

theorem add_succ {n m : Nat} :
    Eq Nat (Nat.add n (Nat.succ m)) (Nat.succ (Nat.add n m)) := by
  induction n with
  | zero =>
    rw [Nat.zero_add];
    rw [Nat.zero_add]
  | succ k ih =>
    rw [Nat.succ_add];
    rw [ih];
    rw [Nat.succ_add]

theorem add_comm {n m : Nat} :
    Eq Nat (Nat.add n m) (Nat.add m n) := by
  induction n with
  | zero =>
    rw [Nat.zero_add];
    rw [add_zero]
  | succ k ih =>
    rw [Nat.succ_add];
    rw [ih];
    rw [add_succ]

#eval Nat.recType (fun n => Nat) 0 (fun n ih => Nat.add (Nat.succ ih) 0) 3

theorem add_assoc {a b c : Nat} :
    Eq Nat (Nat.add (Nat.add a b) c) (Nat.add a (Nat.add b c)) := by
  induction a with
  | zero =>
    rw [Nat.zero_add];
    rw [Nat.zero_add]
  | succ k ih =>
    rw [Nat.succ_add];
    rw [Nat.succ_add];
    rw [ih];
    rw [Nat.succ_add]

theorem mul_zero {n : Nat} : Eq Nat (Nat.mul n 0) 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Nat.succ_mul];
    rw [ih]

-- Explicit-argument helpers so rewrite rules can be instantiated precisely
-- (a lemma with implicit binders cannot be applied positionally).
theorem addSucc (n m : Nat) :
    Eq Nat (Nat.add n (Nat.succ m)) (Nat.succ (Nat.add n m)) := add_succ
theorem addAssoc (a b c : Nat) :
    Eq Nat (Nat.add (Nat.add a b) c) (Nat.add a (Nat.add b c)) := add_assoc
theorem addComm (a b : Nat) : Eq Nat (Nat.add a b) (Nat.add b a) := add_comm

theorem mul_succ {n m : Nat} :
    Eq Nat (Nat.mul n (Nat.succ m)) (Nat.add (Nat.mul n m) n) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul];
    rw [Nat.zero_mul]
  | succ k ih =>
    rw [Nat.succ_mul];
    rw [ih];
    rw [Nat.succ_mul];
    rw [addAssoc (Nat.mul k m) k (Nat.succ m)];
    rw [addAssoc (Nat.mul k m) m (Nat.succ k)];
    rw [addSucc k m];
    rw [addSucc m k];
    rw [addComm k m]

theorem mul_comm {n m : Nat} :
    Eq Nat (Nat.mul n m) (Nat.mul m n) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul];
    rw [mul_zero]
  | succ k ih =>
    rw [Nat.succ_mul];
    rw [ih];
    rw [mul_succ]

theorem succAdd (n m : Nat) :
    Eq Nat (Nat.add (Nat.succ n) m) (Nat.succ (Nat.add n m)) := Nat.succ_add


theorem add_left_comm {a b c : Nat} :
    Eq Nat (Nat.add a (Nat.add b c)) (Nat.add b (Nat.add a c)) := by
  induction a with
  | zero =>
    rw [Nat.zero_add];
    rw [Nat.zero_add]
  | succ k ih =>
    rw [succAdd k (b + c)];
    rw [succAdd k c];
    rw [ih];
    rw [addSucc b (k + c)]
theorem addLeftComm (a b c : Nat) :
    Eq Nat (Nat.add a (Nat.add b c)) (Nat.add b (Nat.add a c)) := add_left_comm

theorem add4_swap (a b c d : Nat) :
    Eq Nat (Nat.add (Nat.add a b) (Nat.add c d)) (Nat.add (Nat.add a c) (Nat.add b d)) := by
  calc {
    (a + b) + (c + d) = a + (b + (c + d)) := addAssoc a b (c + d),
    a + (b + (c + d)) = a + (c + (b + d)) :=
      congrArg Nat Nat (fun x => a + x) (b + (c + d)) (c + (b + d))
        (addLeftComm b c d),
    a + (c + (b + d)) = (a + c) + (b + d) :=
      Eq.symm Nat ((a + c) + (b + d)) (a + (c + (b + d))) (addAssoc a c (b + d))
  }
