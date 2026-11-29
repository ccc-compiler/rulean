-- Order on the builtin Nat, and the finite type `Fin`.

def Nat.lt (a b : Nat) : Prop :=
  Exists Nat (fun k => Eq Nat (Nat.add a (Nat.succ k)) b)

def Nat.le (a b : Nat) : Prop :=
  Exists Nat (fun k => Eq Nat (Nat.add a k) b)

theorem Nat.le_refl (a : Nat) : Nat.le a a :=
  Exists.intro Nat (fun k => Eq Nat (Nat.add a k) a) 0 Nat.add_zero

theorem Nat.le_zero (a : Nat) : Nat.le 0 a :=
  Exists.intro Nat (fun k => Eq Nat (Nat.add 0 k) a) a Nat.zero_add

theorem Nat.zero_lt_succ (n : Nat) : Nat.lt 0 (Nat.succ n) :=
  Exists.intro Nat (fun k => Eq Nat (Nat.add 0 (Nat.succ k)) (Nat.succ n))
    n Nat.zero_add

theorem Nat.lt_succ (a : Nat) : Nat.lt a (Nat.succ a) :=
  Exists.intro Nat (fun k => Eq Nat (Nat.add a (Nat.succ k)) (Nat.succ a))
    0 (Nat.add_one a)

theorem Nat.le_succ (a : Nat) : Nat.le a (Nat.succ a) :=
  Exists.intro Nat (fun k => Eq Nat (Nat.add a k) (Nat.succ a)) 1 (Nat.add_one a)

theorem Nat.lt_irrefl (a : Nat) : Not (Nat.lt a a) :=
  fun h => h False (fun k hk => Nat.add_succ_ne_self a k hk)

theorem Nat.succ_le_succ (a b : Nat) (h : Nat.le a b) :
    Nat.le (Nat.succ a) (Nat.succ b) :=
  Exists.elim Nat (fun k => Eq Nat (Nat.add a k) b)
    (Nat.le (Nat.succ a) (Nat.succ b)) h
    (fun k hk =>
      Exists.intro Nat (fun j => Eq Nat (Nat.add (Nat.succ a) j) (Nat.succ b))
        k (by rw [Nat.succ_add]; rw [hk]))

theorem Nat.succ_lt_succ (a b : Nat) (h : Nat.lt a b) :
    Nat.lt (Nat.succ a) (Nat.succ b) :=
  Exists.elim Nat (fun k => Eq Nat (Nat.add a (Nat.succ k)) b)
    (Nat.lt (Nat.succ a) (Nat.succ b)) h
    (fun k hk =>
      Exists.intro Nat
        (fun j => Eq Nat (Nat.add (Nat.succ a) (Nat.succ j)) (Nat.succ b))
        k (by rw [Nat.succ_add]; rw [hk]))

theorem Nat.le_trans (a b c : Nat) (h1 : Nat.le a b) (h2 : Nat.le b c) :
    Nat.le a c :=
  Exists.elim Nat (fun k => Eq Nat (Nat.add a k) b) (Nat.le a c) h1
    (fun k hk =>
      Exists.elim Nat (fun l => Eq Nat (Nat.add b l) c) (Nat.le a c) h2
        (fun l hl =>
          Exists.intro Nat (fun j => Eq Nat (Nat.add a j) c) (Nat.add k l)
            (by rw [← Nat.add_assoc]; rw [hk]; rw [hl])))

theorem Nat.lt_trans (a b c : Nat) (h1 : Nat.lt a b) (h2 : Nat.lt b c) :
    Nat.lt a c :=
  Exists.elim Nat (fun k => Eq Nat (Nat.add a (Nat.succ k)) b) (Nat.lt a c) h1
    (fun k hk =>
      Exists.elim Nat (fun l => Eq Nat (Nat.add b (Nat.succ l)) c) (Nat.lt a c) h2
        (fun l hl =>
          Exists.intro Nat
            (fun j => Eq Nat (Nat.add a (Nat.succ j)) c)
            (Nat.add (Nat.succ k) l)
            (by rw [Nat.add_succ]; rw [← Nat.add_assoc]; rw [hk];
                rw [← hl]; rw [Nat.add_succ])))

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

theorem Nat.add_succ_ne_zero (a k : Nat) :
    Not (Eq Nat (Nat.add a (Nat.succ k)) 0) :=
  fun h => Nat.succ_ne_zero (Nat.add a k)
    (Eq.trans Nat (Nat.succ (Nat.add a k)) (Nat.add a (Nat.succ k)) 0
      (Eq.symm Nat (Nat.add a (Nat.succ k)) (Nat.succ (Nat.add a k)) Nat.add_succ) h)

theorem Nat.not_lt_zero (a : Nat) : Not (Nat.lt a 0) :=
  fun h => h False (fun k hk => Nat.add_succ_ne_zero a k hk)

theorem Fin.succ_ne_zero (n : Nat) (i : Fin n) :
    Not (Eq (Fin (Nat.succ n)) (Fin.succ n i) (Fin.zero n)) :=
  fun h => Nat.succ_ne_zero i.val
    (congrArg (Fin (Nat.succ n)) Nat (Fin.val (Nat.succ n))
      (Fin.succ n i) (Fin.zero n) h)
