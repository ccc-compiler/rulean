-- Multisets as a quotient of lists by permutation.
--
-- Two lists are permutations when every element occurs equally often.  We
-- define occurrence counting from a Boolean equality test `eqb` (the same
-- computational equality used elsewhere in the finite-set library), then take
-- the quotient of lists by "same count of every element".  Because the
-- relation is count-equality, all the lifted operations reduce to statements
-- about `List.count`.

def List.append {α : Type} (xs ys : List α) : List α :=
  match xs with
  | List.nil => ys
  | List.cons x tail => List.cons α x (List.append tail ys)

-- A branch-free conditional on Nat: `condNat b t f` is `t` when `b = true`
-- and `f` when `b = false` (the kernel reduces `Bool.recType` on literals).
def condNat (b : Bool) (t f : Nat) : Nat :=
  Bool.recType (fun _ => Nat) t f b

-- The number of occurrences of `x` in `l`, decided by `eqb`.
def List.count {α : Type} (eqb : α → α → Bool) (x : α) (l : List α) : Nat :=
  match l with
  | List.nil => 0
  | List.cons y ys =>
      condNat (eqb x y)
        (Nat.succ (List.count eqb x ys))
        (List.count eqb x ys)

-- `condNat` commutes with adding to the "tail count".
theorem condNat_succ_add (b : Bool) (a c : Nat) :
    Eq Nat (condNat b (Nat.succ (Nat.add a c)) (Nat.add a c))
      (Nat.add (condNat b (Nat.succ a) a) c) :=
  Bool.rec
    (fun b =>
      Eq Nat (condNat b (Nat.succ (Nat.add a c)) (Nat.add a c))
        (Nat.add (condNat b (Nat.succ a) a) c))
    (Eq.symm Nat
      (Nat.add (Nat.succ a) c)
      (Nat.succ (Nat.add a c))
      Nat.succ_add)
    (Eq.refl Nat (Nat.add a c))
    b

theorem List.count_append {α : Type} (eqb : α → α → Bool) (x : α)
    (l m : List α) :
    Eq Nat (List.count eqb x (List.append l m))
      (Nat.add (List.count eqb x l) (List.count eqb x m)) := by
  induction l with
  | nil =>
      exact Eq.symm Nat
        (Nat.add 0 (List.count eqb x m))
        (List.count eqb x m)
        Nat.zero_add
  | cons y ys ih =>
      exact Eq.trans Nat
        (List.count eqb x (List.append (List.cons α y ys) m))
        (condNat (eqb x y)
          (Nat.succ (Nat.add (List.count eqb x ys) (List.count eqb x m)))
          (Nat.add (List.count eqb x ys) (List.count eqb x m)))
        (Nat.add (List.count eqb x (List.cons α y ys)) (List.count eqb x m))
        (congrArg Nat Nat
          (fun z => condNat (eqb x y) (Nat.succ z) z)
          (List.count eqb x (List.append ys m))
          (Nat.add (List.count eqb x ys) (List.count eqb x m))
          ih)
        (condNat_succ_add (eqb x y)
          (List.count eqb x ys) (List.count eqb x m))

-- Permutation: equal occurrence count for every element.
def List.Perm {α : Type} (eqb : α → α → Bool)
    (l m : List α) : Prop :=
  (x : α) → Eq Nat (List.count eqb x l) (List.count eqb x m)

theorem List.Perm.refl {α : Type} (eqb : α → α → Bool) (l : List α) :
    List.Perm eqb l l :=
  fun x => Eq.refl Nat (List.count eqb x l)

theorem List.Perm.cons {α : Type} (eqb : α → α → Bool) (x : α)
    (l m : List α) (h : List.Perm eqb l m) :
    List.Perm eqb (List.cons α x l) (List.cons α x m) :=
  fun y =>
    congrArg Nat Nat
      (fun n => condNat (eqb y x) (Nat.succ n) n)
      (List.count eqb y l) (List.count eqb y m) (h y)

theorem List.Perm.append {α : Type} (eqb : α → α → Bool)
    (l l' m m' : List α)
    (hl : List.Perm eqb l l') (hm : List.Perm eqb m m') :
    List.Perm eqb (List.append l m) (List.append l' m') :=
  fun x =>
    Eq.trans Nat
      (List.count eqb x (List.append l m))
      (Nat.add (List.count eqb x l) (List.count eqb x m))
      (List.count eqb x (List.append l' m'))
      (List.count_append eqb x l m)
      (Eq.trans Nat
        (Nat.add (List.count eqb x l) (List.count eqb x m))
        (Nat.add (List.count eqb x l') (List.count eqb x m'))
        (List.count eqb x (List.append l' m'))
        (Eq.trans Nat
          (Nat.add (List.count eqb x l) (List.count eqb x m))
          (Nat.add (List.count eqb x l') (List.count eqb x m))
          (Nat.add (List.count eqb x l') (List.count eqb x m'))
          (congrArg Nat Nat
            (fun z => Nat.add z (List.count eqb x m))
            (List.count eqb x l) (List.count eqb x l') (hl x))
          (congrArg Nat Nat
            (fun z => Nat.add (List.count eqb x l') z)
            (List.count eqb x m) (List.count eqb x m') (hm x)))
        (Eq.symm Nat
          (List.count eqb x (List.append l' m'))
          (Nat.add (List.count eqb x l') (List.count eqb x m'))
          (List.count_append eqb x l' m')))

-- The multiset type: lists modulo permutation.
def Multiset (α : Type) (eqb : α → α → Bool) : Type :=
  Quot (List α) (List.Perm eqb)

def Multiset.ofList {α : Type} (eqb : α → α → Bool) (l : List α) :
    Multiset α eqb :=
  Quot.mk (List α) (List.Perm eqb) l

def Multiset.empty {α : Type} (eqb : α → α → Bool) : Multiset α eqb :=
  Multiset.ofList eqb (List.nil α)

def Multiset.singleton {α : Type} (eqb : α → α → Bool) (x : α) :
    Multiset α eqb :=
  Multiset.ofList eqb (List.cons α x (List.nil α))

-- Counting is a function on multisets: it is insensitive to the
-- representative, since `Perm` is *defined* as count-equality.
def Multiset.count {α : Type} (eqb : α → α → Bool) (x : α)
    (s : Multiset α eqb) : Nat :=
  Quot.lift (List α) Nat (List.Perm eqb)
    (fun l => List.count eqb x l)
    (fun l m h => h x)
    s

-- Insertion respects the relation, so it lifts to multisets.
def Multiset.cons {α : Type} (eqb : α → α → Bool) (x : α)
    (s : Multiset α eqb) : Multiset α eqb :=
  Quot.lift (List α) (Multiset α eqb) (List.Perm eqb)
    (fun l => Multiset.ofList eqb (List.cons α x l))
    (fun l m h =>
      Quot.sound (List α) (List.Perm eqb)
        (List.cons α x l) (List.cons α x m)
        (List.Perm.cons eqb x l m h))
    s

-- Multiset sum, by the curried double lift.  The well-definedness proof is
-- exactly the fact that appending respects permutation on both sides.
def Multiset.append {α : Type} (eqb : α → α → Bool)
    (s t : Multiset α eqb) : Multiset α eqb :=
  Quot.lift₂ (List α) (List α) (Multiset α eqb)
    (List.Perm eqb) (List.Perm eqb)
    (fun l m => Multiset.ofList eqb (List.append l m))
    (fun l l' m m' hl hm =>
      Quot.sound (List α) (List.Perm eqb)
        (List.append l m) (List.append l' m')
        (List.Perm.append eqb l l' m m' hl hm))
    (List.Perm.refl eqb) (List.Perm.refl eqb)
    s t

-- The lifted operations compute on `ofList`.
theorem Multiset.count_ofList {α : Type} (eqb : α → α → Bool) (x : α)
    (l : List α) :
    Eq Nat (Multiset.count eqb x (Multiset.ofList eqb l))
      (List.count eqb x l) := rfl

theorem Multiset.cons_ofList {α : Type} (eqb : α → α → Bool) (x : α)
    (l : List α) :
    Eq (Multiset α eqb)
      (Multiset.cons eqb x (Multiset.ofList eqb l))
      (Multiset.ofList eqb (List.cons α x l)) := rfl

theorem Multiset.append_ofList {α : Type} (eqb : α → α → Bool)
    (l m : List α) :
    Eq (Multiset α eqb)
      (Multiset.append eqb (Multiset.ofList eqb l) (Multiset.ofList eqb m))
      (Multiset.ofList eqb (List.append l m)) := rfl

-- Representative independence, stated directly: permuted lists are equal
-- multisets.
theorem Multiset.ofList_perm {α : Type} (eqb : α → α → Bool)
    (l m : List α) (h : List.Perm eqb l m) :
    Eq (Multiset α eqb) (Multiset.ofList eqb l) (Multiset.ofList eqb m) :=
  Quot.sound (List α) (List.Perm eqb) l m h

-- A Boolean equality test, to exercise the construction concretely.
def Bool.eqb (a b : Bool) : Bool :=
  Bool.recType (fun _ => Bool)
    b
    (Bool.recType (fun _ => Bool) Bool.false Bool.true b)
    a

def bm : Multiset Bool Bool.eqb :=
  Multiset.ofList Bool.eqb
    (List.cons Bool Bool.true (List.cons Bool Bool.false (List.nil Bool)))

#eval Multiset.count Bool.eqb Bool.true bm
#eval Multiset.count Bool.eqb Bool.false bm
#eval Multiset.count Bool.eqb Bool.true (Multiset.append Bool.eqb bm bm)
#eval Multiset.count Bool.eqb Bool.false (Multiset.cons Bool.eqb Bool.false bm)

theorem bm_count_true : Eq Nat (Multiset.count Bool.eqb Bool.true bm) 1 := rfl
theorem bm_count_false : Eq Nat (Multiset.count Bool.eqb Bool.false bm) 1 := rfl
theorem bm_append_true :
    Eq Nat (Multiset.count Bool.eqb Bool.true
      (Multiset.append Bool.eqb bm bm)) 2 := rfl

theorem bm_swap_perm :
    List.Perm Bool.eqb
      (List.cons Bool Bool.true (List.cons Bool Bool.false (List.nil Bool)))
      (List.cons Bool Bool.false (List.cons Bool Bool.true (List.nil Bool))) :=
  fun x =>
    Bool.rec
      (fun x =>
        Eq Nat
          (List.count Bool.eqb x
            (List.cons Bool Bool.true (List.cons Bool Bool.false (List.nil Bool))))
          (List.count Bool.eqb x
            (List.cons Bool Bool.false (List.cons Bool Bool.true (List.nil Bool)))))
      (Eq.refl Nat 1)
      (Eq.refl Nat 1)
      x

theorem bm_swap_eq :
    Eq (Multiset Bool Bool.eqb)
      (Multiset.ofList Bool.eqb
        (List.cons Bool Bool.true (List.cons Bool Bool.false (List.nil Bool))))
      (Multiset.ofList Bool.eqb
        (List.cons Bool Bool.false (List.cons Bool Bool.true (List.nil Bool)))) :=
  Multiset.ofList_perm Bool.eqb
    (List.cons Bool Bool.true (List.cons Bool Bool.false (List.nil Bool)))
    (List.cons Bool Bool.false (List.cons Bool Bool.true (List.nil Bool)))
    bm_swap_perm

-- Appending is commutative on multisets: the representative-level proof uses
-- `count_append` and `Nat.add_comm`, then two `Quot.ind`s lift it.
theorem List.Perm.append_comm {α : Type} (eqb : α → α → Bool)
    (l m : List α) :
    List.Perm eqb (List.append l m) (List.append m l) :=
  fun x =>
    Eq.trans Nat
      (List.count eqb x (List.append l m))
      (Nat.add (List.count eqb x l) (List.count eqb x m))
      (List.count eqb x (List.append m l))
      (List.count_append eqb x l m)
      (Eq.trans Nat
        (Nat.add (List.count eqb x l) (List.count eqb x m))
        (Nat.add (List.count eqb x m) (List.count eqb x l))
        (List.count eqb x (List.append m l))
        Nat.add_comm
        (Eq.symm Nat
          (List.count eqb x (List.append m l))
          (Nat.add (List.count eqb x m) (List.count eqb x l))
          (List.count_append eqb x m l)))

theorem Multiset.append_comm {α : Type} (eqb : α → α → Bool)
    (s t : Multiset α eqb) :
    Eq (Multiset α eqb)
      (Multiset.append eqb s t) (Multiset.append eqb t s) :=
  Quot.ind (List α) (List.Perm eqb)
    (fun a =>
      Eq (Multiset α eqb)
        (Multiset.append eqb a t) (Multiset.append eqb t a))
    (fun l =>
      Quot.ind (List α) (List.Perm eqb)
        (fun b =>
          Eq (Multiset α eqb)
            (Multiset.append eqb (Multiset.ofList eqb l) b)
            (Multiset.append eqb b (Multiset.ofList eqb l)))
        (fun m =>
          Multiset.ofList_perm eqb
            (List.append l m) (List.append m l)
            (List.Perm.append_comm eqb l m))
        t)
    s

-- v0.64: multiset laws

theorem List.append_assoc {α : Type} (l m n : List α) :
    Eq (List α) (List.append (List.append l m) n)
      (List.append l (List.append m n)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [ih]; rfl

-- Equal lists are permutations (for any equality test).
theorem List.Perm.of_eq {α : Type} (eqb : α → α → Bool)
    (l m : List α) (h : Eq (List α) l m) :
    List.Perm eqb l m :=
  fun x =>
    congrArg (List α) Nat (fun l => List.count eqb x l) l m h

theorem List.Perm.append_assoc {α : Type} (eqb : α → α → Bool)
    (l m n : List α) :
    List.Perm eqb
      (List.append (List.append l m) n)
      (List.append l (List.append m n)) :=
  List.Perm.of_eq eqb
    (List.append (List.append l m) n)
    (List.append l (List.append m n))
    (List.append_assoc l m n)

theorem Multiset.count_empty {α : Type} (eqb : α → α → Bool) (x : α) :
    Eq Nat (Multiset.count eqb x (Multiset.empty eqb)) 0 := rfl

theorem Multiset.count_cons {α : Type} (eqb : α → α → Bool)
    (x y : α) (s : Multiset α eqb) :
    Eq Nat (Multiset.count eqb x (Multiset.cons eqb y s))
      (condNat (eqb x y)
        (Nat.succ (Multiset.count eqb x s))
        (Multiset.count eqb x s)) :=
  Quot.ind (List α) (List.Perm eqb)
    (fun a =>
      Eq Nat (Multiset.count eqb x (Multiset.cons eqb y a))
        (condNat (eqb x y)
          (Nat.succ (Multiset.count eqb x a))
          (Multiset.count eqb x a)))
    (fun l => Eq.refl Nat (List.count eqb x (List.cons α y l)))
    s

theorem Multiset.count_append {α : Type} (eqb : α → α → Bool)
    (x : α) (s t : Multiset α eqb) :
    Eq Nat (Multiset.count eqb x (Multiset.append eqb s t))
      (Nat.add (Multiset.count eqb x s) (Multiset.count eqb x t)) :=
  Quot.ind (List α) (List.Perm eqb)
    (fun a =>
      Eq Nat (Multiset.count eqb x (Multiset.append eqb a t))
        (Nat.add (Multiset.count eqb x a) (Multiset.count eqb x t)))
    (fun l =>
      Quot.ind (List α) (List.Perm eqb)
        (fun b =>
          Eq Nat (Multiset.count eqb x
                  (Multiset.append eqb (Multiset.ofList eqb l) b))
            (Nat.add (Multiset.count eqb x (Multiset.ofList eqb l))
              (Multiset.count eqb x b)))
        (fun m => List.count_append eqb x l m)
        t)
    s

theorem Multiset.cons_eq_append_singleton {α : Type} (eqb : α → α → Bool)
    (x : α) (s : Multiset α eqb) :
    Eq (Multiset α eqb)
      (Multiset.cons eqb x s)
      (Multiset.append eqb (Multiset.singleton eqb x) s) :=
  Quot.ind (List α) (List.Perm eqb)
    (fun a =>
      Eq (Multiset α eqb)
        (Multiset.cons eqb x a)
        (Multiset.append eqb (Multiset.singleton eqb x) a))
    (fun l => Eq.refl (Multiset α eqb) (Multiset.ofList eqb (List.cons α x l)))
    s

theorem Multiset.append_assoc {α : Type} (eqb : α → α → Bool)
    (s t u : Multiset α eqb) :
    Eq (Multiset α eqb)
      (Multiset.append eqb (Multiset.append eqb s t) u)
      (Multiset.append eqb s (Multiset.append eqb t u)) :=
  Quot.ind (List α) (List.Perm eqb)
    (fun a =>
      Eq (Multiset α eqb)
        (Multiset.append eqb (Multiset.append eqb a t) u)
        (Multiset.append eqb a (Multiset.append eqb t u)))
    (fun l =>
      Quot.ind (List α) (List.Perm eqb)
        (fun b =>
          Eq (Multiset α eqb)
            (Multiset.append eqb
              (Multiset.append eqb (Multiset.ofList eqb l) b) u)
            (Multiset.append eqb (Multiset.ofList eqb l)
              (Multiset.append eqb b u)))
        (fun m =>
          Quot.ind (List α) (List.Perm eqb)
            (fun c =>
              Eq (Multiset α eqb)
                (Multiset.append eqb
                  (Multiset.append eqb (Multiset.ofList eqb l)
                    (Multiset.ofList eqb m)) c)
                (Multiset.append eqb (Multiset.ofList eqb l)
                  (Multiset.append eqb (Multiset.ofList eqb m) c)))
            (fun n =>
              Multiset.ofList_perm eqb
                (List.append (List.append l m) n)
                (List.append l (List.append m n))
                (List.Perm.append_assoc eqb l m n))
            u)
        t)
    s
