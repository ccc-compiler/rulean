-- Finite types are duplicate-free list enumerations with a proof that every
-- element occurs. Packaging this as a Subtype avoids the broken generic
-- structure recursor for a dependent proof field.

def List.length {α : Type} (xs : List α) : Nat :=
  match xs with
  | nil => 0
  | cons x ys => Nat.succ (List.length ys)

def List.map {α β : Type} (f : α → β) (xs : List α) : List β :=
  match xs with
  | nil => List.nil β
  | cons x tail => List.cons β (f x) (List.map f tail)

theorem List.length_map {α β : Type} (f : α → β) (xs : List α) :
    Eq Nat (List.length (List.map f xs)) (List.length xs) := by
  induction xs with
  | nil => rfl
  | cons x tail ih => simp [List.map, List.length, ih]

def List.append {α : Type} (xs ys : List α) : List α :=
  match xs with
  | nil => ys
  | cons x tail => List.cons α x (List.append tail ys)

theorem List.length_append {α : Type} (xs ys : List α) :
    Eq Nat (List.length (List.append xs ys))
      (Nat.add (List.length xs) (List.length ys)) := by
  induction xs with
  | nil => simp [List.append, List.length, Nat.zero_add]
  | cons x tail ih =>
      simp [List.append, List.length, Nat.succ_add, ih]

def List.Mem {α : Type} (x : α) (xs : List α) : Prop :=
  match xs with
  | nil => False
  | cons y ys => Or (Eq α x y) (List.Mem x ys)

theorem List.map_append {α β : Type} (f : α → β) (xs ys : List α) :
    Eq (List β) (List.map f (List.append xs ys))
      (List.append (List.map f xs) (List.map f ys)) := by
  induction xs with
  | nil => rfl
  | cons x tail ih => simp [List.map, List.append, ih]

theorem List.map_id {α : Type} (xs : List α) :
    Eq (List α) (List.map (fun x => x) xs) xs := by
  induction xs with
  | nil => rfl
  | cons x tail ih => simp [List.map, ih]

theorem List.map_comp {α β γ : Type} (g : β → γ) (f : α → β)
    (xs : List α) :
    Eq (List γ) (List.map g (List.map f xs))
      (List.map (fun x => g (f x)) xs) := by
  induction xs with
  | nil => rfl
  | cons x tail ih => simp [List.map, ih]

theorem List.mem_map {α β : Type} (f : α → β) (x : α)
    (xs : List α) :
    List.Mem x xs → List.Mem (f x) (List.map f xs) := by
  induction xs with
  | nil => exact fun h => False.elim _ h
  | cons y ys ih => exact fun h =>
      Or.elim (Eq α x y) (List.Mem x ys)
        (List.Mem (f x) (List.map f (List.cons α y ys))) h
        (fun hxy => Or.inl (Eq β (f x) (f y))
          (List.Mem (f x) (List.map f ys))
          (congrArg α β f x y hxy))
        (fun htail => Or.inr (Eq β (f x) (f y))
          (List.Mem (f x) (List.map f ys)) (ih htail))

def Injective {α β : Type} (f : α → β) : Prop :=
  (x y : α) → Eq β (f x) (f y) → Eq α x y

theorem List.mem_map_reflect {α β : Type} (f : α → β) (x : α)
    (xs : List α) (hinj : Injective f) :
    List.Mem (f x) (List.map f xs) → List.Mem x xs := by
  induction xs with
  | nil => exact fun h => False.elim _ h
  | cons y ys ih => exact fun h =>
      Or.elim (Eq β (f x) (f y))
        (List.Mem (f x) (List.map f ys))
        (List.Mem x (List.cons α y ys)) h
        (fun hxy => Or.inl (Eq α x y) (List.Mem x ys)
          (hinj x y hxy))
        (fun htail => Or.inr (Eq α x y) (List.Mem x ys) (ih htail))

theorem List.mem_map_iff_injective {α β : Type} (f : α → β) (x : α)
    (xs : List α) (hinj : Injective f) :
    Iff (List.Mem x xs) (List.Mem (f x) (List.map f xs)) :=
  Iff.intro (List.Mem x xs)
    (List.Mem (f x) (List.map f xs))
    (List.mem_map f x xs)
    (List.mem_map_reflect f x xs hinj)

theorem List.mem_append {α : Type} (x : α) (xs ys : List α) :
    Iff (List.Mem x (List.append xs ys))
      (Or (List.Mem x xs) (List.Mem x ys)) := by
  induction xs with
  | nil =>
      exact Iff.intro
        (List.Mem x ys)
        (Or (List.Mem x (List.nil α)) (List.Mem x ys))
        (fun h => Or.inr (List.Mem x (List.nil α)) (List.Mem x ys) h)
        (fun h => Or.elim (List.Mem x (List.nil α)) (List.Mem x ys)
          (List.Mem x ys) h
          (fun impossible => False.elim (List.Mem x ys) impossible)
          (fun hy => hy))
  | cons a tail ih =>
      exact Iff.intro
        (List.Mem x (List.cons α a (List.append tail ys)))
        (Or (List.Mem x (List.cons α a tail)) (List.Mem x ys))
        (fun h => Or.elim (Eq α x a) (List.Mem x (List.append tail ys))
          (Or (List.Mem x (List.cons α a tail)) (List.Mem x ys)) h
          (fun hEq => Or.inl
            (List.Mem x (List.cons α a tail)) (List.Mem x ys)
            (Or.inl (Eq α x a) (List.Mem x tail) hEq))
          (fun htail => Or.elim
            (List.Mem x tail) (List.Mem x ys)
            (Or (List.Mem x (List.cons α a tail)) (List.Mem x ys))
            (Iff.mp (List.Mem x (List.append tail ys))
              (Or (List.Mem x tail) (List.Mem x ys)) ih htail)
            (fun ht => Or.inl
              (List.Mem x (List.cons α a tail)) (List.Mem x ys)
              (Or.inr (Eq α x a) (List.Mem x tail) ht))
            (fun hy => Or.inr
              (List.Mem x (List.cons α a tail)) (List.Mem x ys) hy)))
        (fun h => Or.elim
          (List.Mem x (List.cons α a tail)) (List.Mem x ys)
          (List.Mem x (List.cons α a (List.append tail ys))) h
          (fun hx => Or.elim (Eq α x a) (List.Mem x tail)
            (List.Mem x (List.cons α a (List.append tail ys))) hx
            (fun hEq => Or.inl
              (Eq α x a) (List.Mem x (List.append tail ys)) hEq)
            (fun ht => Or.inr
              (Eq α x a) (List.Mem x (List.append tail ys))
              (Iff.mpr (List.Mem x (List.append tail ys))
                (Or (List.Mem x tail) (List.Mem x ys)) ih
                (Or.inl (List.Mem x tail) (List.Mem x ys) ht))))
          (fun hy => Or.inr
            (Eq α x a) (List.Mem x (List.append tail ys))
            (Iff.mpr (List.Mem x (List.append tail ys))
              (Or (List.Mem x tail) (List.Mem x ys)) ih
              (Or.inr (List.Mem x tail) (List.Mem x ys) hy))))

def List.Nodup {α : Type} (xs : List α) : Prop :=
  match xs with
  | nil => True
  | cons x ys => And (Not (List.Mem x ys)) (List.Nodup ys)

def List.Disjoint {α : Type} (xs ys : List α) : Prop :=
  (x : α) → List.Mem x xs → Not (List.Mem x ys)

theorem List.nodup_append {α : Type} (xs ys : List α) :
    List.Nodup xs → List.Nodup ys → List.Disjoint xs ys →
      List.Nodup (List.append xs ys) := by
  induction xs with
  | nil => exact fun hx hy hdisj => hy
  | cons a tail ih =>
      exact fun hx hy hdisj =>
        And.intro
          (Not (List.Mem a (List.append tail ys)))
          (List.Nodup (List.append tail ys))
          (fun hmem => Or.elim
            (List.Mem a tail) (List.Mem a ys) False
            (Iff.mp (List.Mem a (List.append tail ys))
              (Or (List.Mem a tail) (List.Mem a ys))
              (List.mem_append a tail ys) hmem)
            (And.left (Not (List.Mem a tail)) (List.Nodup tail) hx)
            (hdisj a
              (Or.inl (Eq α a a) (List.Mem a tail) (Eq.refl α a))))
          (ih
            (And.right (Not (List.Mem a tail)) (List.Nodup tail) hx)
            hy
            (fun x hxTail => hdisj x
              (Or.inr (Eq α x a) (List.Mem x tail) hxTail)))

theorem List.nodup_map {α β : Type} (f : α → β) (xs : List α) :
    Injective f → List.Nodup xs → List.Nodup (List.map f xs) := by
  induction xs with
  | nil => exact fun hinj hnodup => hnodup
  | cons a tail ih => exact fun hinj hnodup =>
      And.intro
        (Not (List.Mem (f a) (List.map f tail)))
        (List.Nodup (List.map f tail))
        (fun hmem =>
          (And.left (Not (List.Mem a tail)) (List.Nodup tail) hnodup)
            (List.mem_map_reflect f a tail hinj hmem))
        (ih hinj
          (And.right (Not (List.Mem a tail)) (List.Nodup tail) hnodup))

structure Subtype (α : Type) (p : α → Prop) where {
  val : α,
  property : p val
}

def Finset (α : Type) : Type := Subtype (List α) List.Nodup

def Finset.empty (α : Type) : Finset α :=
  Subtype.mk (List α) List.Nodup (List.nil α)
    (fun p hp => hp)

def Finset.singleton {α : Type} (a : α) : Finset α :=
  Subtype.mk (List α) List.Nodup
    (List.cons α a (List.nil α))
    (And.intro (Not (List.Mem a (List.nil α)))
      (List.Nodup (List.nil α))
      (fun h => h)
      (fun p hp => hp))

def Finset.elements {α : Type} (s : Finset α) : List α :=
  Subtype.val (List α) List.Nodup s

def Finset.nodup {α : Type} (s : Finset α) : List.Nodup (Finset.elements s) :=
  Subtype.property (List α) List.Nodup s

def Finset.mem {α : Type} (a : α) (s : Finset α) : Prop :=
  List.Mem a (Finset.elements s)

def Finset.subset {α : Type} (s t : Finset α) : Prop :=
  (x : α) → Finset.mem x s → Finset.mem x t

def Finset.disjoint {α : Type} (s t : Finset α) : Prop :=
  List.Disjoint (Finset.elements s) (Finset.elements t)

def Finset.card {α : Type} (s : Finset α) : Nat :=
  List.length (Finset.elements s)

def Finset.insert {α : Type} (a : α) (s : Finset α)
    (notMem : Not (Finset.mem a s)) : Finset α :=
  Subtype.mk (List α) List.Nodup
    (List.cons α a (Finset.elements s))
    (And.intro (Not (List.Mem a (Finset.elements s)))
      (List.Nodup (Finset.elements s))
      notMem
      (Subtype.property (List α) List.Nodup s))

def Finset.unionDisjoint {α : Type} (s t : Finset α)
    (h : Finset.disjoint s t) : Finset α :=
  Subtype.mk (List α) List.Nodup
    (List.append (Finset.elements s) (Finset.elements t))
    (List.nodup_append (Finset.elements s) (Finset.elements t)
      (Subtype.property (List α) List.Nodup s)
      (Subtype.property (List α) List.Nodup t)
      h)

def Finset.image {α β : Type} (f : α → β) (s : Finset α)
    (hinj : Injective f) : Finset β :=
  Subtype.mk (List β) List.Nodup
    (List.map f (Finset.elements s))
    (List.nodup_map f (Finset.elements s) hinj (Finset.nodup s))

theorem Finset.empty_not_mem {α : Type} (a : α) :
    Not (Finset.mem a (Finset.empty α)) :=
  fun h => h

theorem Finset.singleton_mem {α : Type} (a : α) :
    Finset.mem a (Finset.singleton a) :=
  Or.inl (Eq α a a) False (Eq.refl α a)

theorem Finset.card_empty (α : Type) :
    Eq Nat (Finset.card (Finset.empty α)) 0 := rfl

theorem Finset.card_singleton {α : Type} (a : α) :
    Eq Nat (Finset.card (Finset.singleton a)) 1 := rfl

theorem Finset.insert_mem {α : Type} (a : α) (s : Finset α)
    (notMem : Not (Finset.mem a s)) :
    Finset.mem a (Finset.insert a s notMem) :=
  Or.inl (Eq α a a) (List.Mem a (Finset.elements s)) (Eq.refl α a)

theorem Finset.mem_of_mem_insert {α : Type} (a x : α) (s : Finset α)
    (notMem : Not (Finset.mem a s)) (h : Finset.mem x s) :
    Finset.mem x (Finset.insert a s notMem) :=
  Or.inr (Eq α x a) (List.Mem x (Finset.elements s)) h

theorem Finset.mem_insert_iff {α : Type} (a x : α) (s : Finset α)
    (notMem : Not (Finset.mem a s)) :
    Iff (Finset.mem x (Finset.insert a s notMem))
      (Or (Eq α x a) (Finset.mem x s)) :=
  Iff.intro
    (Finset.mem x (Finset.insert a s notMem))
    (Or (Eq α x a) (Finset.mem x s))
    (fun h => h)
    (fun h => h)

theorem Finset.subset_refl {α : Type} (s : Finset α) :
    Finset.subset s s := fun x hx => hx

theorem Finset.subset_trans {α : Type} (s t u : Finset α)
    (hst : Finset.subset s t) (htu : Finset.subset t u) :
    Finset.subset s u := fun x hx => htu x (hst x hx)

theorem Finset.mem_unionDisjoint_iff {α : Type} (x : α)
    (s t : Finset α) (h : Finset.disjoint s t) :
    Iff (Finset.mem x (Finset.unionDisjoint s t h))
      (Or (Finset.mem x s) (Finset.mem x t)) :=
  List.mem_append x (Finset.elements s) (Finset.elements t)

theorem Finset.card_unionDisjoint {α : Type} (s t : Finset α)
    (h : Finset.disjoint s t) :
    Eq Nat (Finset.card (Finset.unionDisjoint s t h))
      (Nat.add (Finset.card s) (Finset.card t)) :=
  List.length_append (Finset.elements s) (Finset.elements t)

theorem Finset.card_image {α β : Type} (f : α → β) (s : Finset α)
    (hinj : Injective f) :
    Eq Nat (Finset.card (Finset.image f s hinj)) (Finset.card s) :=
  List.length_map f (Finset.elements s)

theorem Finset.mem_image_iff {α β : Type} (f : α → β) (s : Finset α)
    (hinj : Injective f) (x : α) :
    Iff (Finset.mem x s)
      (Finset.mem (f x) (Finset.image f s hinj)) :=
  List.mem_map_iff_injective f x (Finset.elements s) hinj

def Nat.singleton_image : Finset Nat :=
  Finset.image (fun n => n) (Finset.singleton 4) (fun a b h => h)

#eval Finset.card Nat.singleton_image

theorem Nat.singleton_image_card : Eq Nat (Finset.card Nat.singleton_image) 1 := rfl



theorem Finset.card_insert {α : Type} (a : α) (s : Finset α)
    (notMem : Not (Finset.mem a s)) :
    Eq Nat (Finset.card (Finset.insert a s notMem))
      (Nat.succ (Finset.card s)) := rfl

def Fintype (α : Type) : Type :=
  Subtype (List α)
    (fun xs => And (List.Nodup xs) ((x : α) → List.Mem x xs))

def Fintype.elements {α : Type} (F : Fintype α) : List α :=
  Subtype.val (List α)
    (fun xs => And (List.Nodup xs) ((x : α) → List.Mem x xs)) F

def Fintype.valid {α : Type} (F : Fintype α) :
    And (List.Nodup (Fintype.elements F))
      ((x : α) → List.Mem x (Fintype.elements F)) :=
  Subtype.property (List α)
    (fun xs => And (List.Nodup xs) ((x : α) → List.Mem x xs)) F

def Fintype.nodup {α : Type} (F : Fintype α) :
    List.Nodup (Fintype.elements F) :=
  And.left (List.Nodup (Fintype.elements F))
    ((x : α) → List.Mem x (Fintype.elements F)) (Fintype.valid F)

def Fintype.complete {α : Type} (F : Fintype α) (x : α) :
    List.Mem x (Fintype.elements F) :=
  And.right (List.Nodup (Fintype.elements F))
    ((x : α) → List.Mem x (Fintype.elements F)) (Fintype.valid F) x

def Fintype.cardOf {α : Type} (F : Fintype α) : Nat :=
  List.length (Fintype.elements F)

def Fintype.card (α : Type) {F : Fintype α} : Nat :=
  Fintype.cardOf F

def Fintype.toFinset {α : Type} (F : Fintype α) : Finset α :=
  Subtype.mk (List α) List.Nodup
    (Fintype.elements F) (Fintype.nodup F)

theorem Fintype.mem_toFinset {α : Type} (F : Fintype α) (x : α) :
    Finset.mem x (Fintype.toFinset F) :=
  Fintype.complete F x

theorem Fintype.toFinset_card {α : Type} (F : Fintype α) :
    Eq Nat (Finset.card (Fintype.toFinset F)) (Fintype.cardOf F) := rfl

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

theorem Bool.false_ne_true : Not (Eq Bool Bool.false Bool.true) :=
  fun h => Nat.succ_ne_zero 0
    (congrArg Bool Nat Bool.toNat Bool.false Bool.true h)

inductive Decidable (p : Prop) where {
  isTrue : p → Decidable p,
  isFalse : Not p → Decidable p
}

theorem Decidable.complete (p : Prop) (d : Decidable p) : Or p (Not p) :=
  Decidable.rec p
    (fun d => Or p (Not p))
    (fun h => Or.inl p (Not p) h)
    (fun hn => Or.inr p (Not p) hn)
    d

def Decidable.toBool {p : Prop} (d : Decidable p) : Bool :=
  Decidable.recType p (fun _ => Bool)
    (fun h => Bool.true)
    (fun h => Bool.false)
    d

structure DecidableEq (α : Type) where {
  decEq : (a b : α) → Decidable (Eq α a b)
}

def DecidableEq.decide {α : Type} {D : DecidableEq α} (a b : α) :
    Decidable (Eq α a b) :=
  DecidableEq.decEq α D a b

theorem DecidableEq.eq_or_ne {α : Type} {D : DecidableEq α} (a b : α) :
    Or (Eq α a b) (Not (Eq α a b)) :=
  Decidable.complete (Eq α a b) (DecidableEq.decEq α D a b)

def Decidable.or {p q : Prop} (dp : Decidable p) (dq : Decidable q) :
    Decidable (Or p q) :=
  match dp with
  | Decidable.isTrue hp =>
      Decidable.isTrue (Or p q) (Or.inl p q hp)
  | Decidable.isFalse hnp =>
      match dq with
      | Decidable.isTrue hq =>
          Decidable.isTrue (Or p q) (Or.inr p q hq)
      | Decidable.isFalse hnq =>
          Decidable.isFalse (Or p q)
            (fun hor => Or.elim p q False hor hnp hnq)

def List.decMem {α : Type} (D : DecidableEq α) (x : α)
    (xs : List α) : Decidable (List.Mem x xs) :=
  List.recType α
    (fun xs => Decidable (List.Mem x xs))
    (Decidable.isFalse (List.Mem x (List.nil α)) (fun h => h))
    (fun y ys ih =>
      Decidable.or (DecidableEq.decEq α D x y) ih)
    xs

def List.dedupStep {α : Type} (x : α) (ys : List α)
    (d : Decidable (List.Mem x ys)) : List α :=
  Decidable.recType (List.Mem x ys) (fun _ => List α)
    (fun h => ys)
    (fun h => List.cons α x ys)
    d

def List.dedup {α : Type} (D : DecidableEq α) (xs : List α) : List α :=
  match xs with
  | List.nil => List.nil α
  | List.cons x tail =>
      List.dedupStep x (List.dedup D tail)
        (List.decMem D x (List.dedup D tail))

def List.filterStep {α : Type} (x : α) (tail : List α) (keep : Bool) :
    List α :=
  if keep then List.cons α x tail else tail

def List.filterBool {α : Type} (p : α → Bool) (xs : List α) : List α :=
  match xs with
  | List.nil => List.nil α
  | List.cons x tail =>
      List.filterStep x (List.filterBool p tail) (p x)

theorem List.mem_filterBool_subset {α : Type} (p : α → Bool)
    (x : α) (xs : List α) :
    List.Mem x (List.filterBool p xs) → List.Mem x xs := by
  induction xs with
  | nil => exact fun h => h
  | cons a tail ih =>
      exact Bool.rec
        (fun b => List.Mem x (List.filterStep a (List.filterBool p tail) b) →
          List.Mem x (List.cons α a tail))
        (fun hx => Or.elim (Eq α x a)
          (List.Mem x (List.filterBool p tail))
          (List.Mem x (List.cons α a tail)) hx
          (fun hxa => Or.inl (Eq α x a) (List.Mem x tail) hxa)
          (fun htail => Or.inr (Eq α x a) (List.Mem x tail) (ih htail)))
        (fun hx => Or.inr (Eq α x a) (List.Mem x tail) (ih hx))
        (p a)

theorem List.nodup_filterBool {α : Type} (p : α → Bool)
    (xs : List α) :
    List.Nodup xs → List.Nodup (List.filterBool p xs) := by
  induction xs with
  | nil => exact fun h => h
  | cons a tail ih =>
      exact fun hnodup => Bool.rec
        (fun b => List.Nodup (List.cons α a tail) →
          List.Nodup (List.filterStep a (List.filterBool p tail) b))
        (fun h => And.intro
          (Not (List.Mem a (List.filterBool p tail)))
          (List.Nodup (List.filterBool p tail))
          (fun hmem =>
            (And.left (Not (List.Mem a tail)) (List.Nodup tail) h)
              (List.mem_filterBool_subset p a tail hmem))
          (ih (And.right (Not (List.Mem a tail)) (List.Nodup tail) h)))
        (fun h => ih (And.right (Not (List.Mem a tail)) (List.Nodup tail) h))
        (p a) hnodup

theorem List.nodup_dedup {α : Type} (D : DecidableEq α) (xs : List α) :
    List.Nodup (List.dedup D xs) := by
  induction xs with
  | nil => exact (fun p hp => hp)
  | cons x tail ih =>
      exact Decidable.rec (List.Mem x (List.dedup D tail))
        (fun d => List.Nodup
          (List.dedupStep x (List.dedup D tail) d))
        (fun h => ih)
        (fun h => And.intro (Not (List.Mem x (List.dedup D tail)))
          (List.Nodup (List.dedup D tail)) h ih)
        (List.decMem D x (List.dedup D tail))

def Finset.union {α : Type} (D : DecidableEq α)
    (s t : Finset α) : Finset α :=
  Subtype.mk (List α) List.Nodup
    (List.dedup D (List.append (Finset.elements s) (Finset.elements t)))
    (List.nodup_dedup D
      (List.append (Finset.elements s) (Finset.elements t)))

def Finset.filter {α : Type} (p : α → Bool) (s : Finset α) : Finset α :=
  Subtype.mk (List α) List.Nodup
    (List.filterBool p (Finset.elements s))
    (List.nodup_filterBool p (Finset.elements s) (Finset.nodup s))

theorem Finset.filter_subset {α : Type} (p : α → Bool)
    (s : Finset α) : Finset.subset (Finset.filter p s) s :=
  fun x hx => List.mem_filterBool_subset p x (Finset.elements s) hx

-- v0.62: filter membership iff and monotonicity

-- Forward: x ∈ filterBool p xs → p x = true
-- (Bool.rec order: true branch first, false branch second)
theorem List.mem_filterBool_to_pred {α : Type} (p : α → Bool)
    (x : α) (xs : List α) :
    List.Mem x (List.filterBool p xs) → Eq Bool (p x) Bool.true := by
  induction xs with
  | nil => exact fun h => False.elim _ h
  | cons a tail ih =>
      -- filterBool (cons a tail) = filterStep a (filterBool tail) (p a)
      -- Bool.rec motive true_branch false_branch (p a)
      -- true branch (p a = true): filterStep ... true = cons a (filterBool tail)
      --   membership: x=a ∨ x ∈ filterBool tail
      -- false branch (p a = false): filterStep ... false = filterBool tail
      --   membership: x ∈ filterBool tail → ih
      exact fun hx =>
        Bool.rec
          (fun b =>
            Eq Bool b (p a) →
            List.Mem x (List.filterStep a (List.filterBool p tail) b) →
            Eq Bool (p x) Bool.true)
          -- TRUE branch: b=true, heq : true = p a, htrue : x ∈ cons a (filterBool tail)
          (fun heqT htrue =>
            Or.elim (Eq α x a) (List.Mem x (List.filterBool p tail))
              (Eq Bool (p x) Bool.true) htrue
              (fun hxa =>
                Eq.trans Bool (p x) (p a) Bool.true
                  (congrArg α Bool p x a hxa)
                  (Eq.symm Bool Bool.true (p a) heqT))
              (fun htailMem => ih htailMem))
          -- FALSE branch: b=false, _heqF : false = p a, hfalse : x ∈ filterBool tail
          (fun _heqF hfalse => ih hfalse)
          (p a) (Eq.refl Bool (p a)) hx

-- Backward: (x ∈ xs ∧ p x = true) → x ∈ filterBool p xs
theorem List.mem_filterBool_of_mem_and_pred {α : Type} (p : α → Bool)
    (x : α) (xs : List α) :
    And (List.Mem x xs) (Eq Bool (p x) Bool.true) →
      List.Mem x (List.filterBool p xs) := by
  induction xs with
  | nil => exact fun h => False.elim _ (And.left _ _ h)
  | cons a tail ih =>
      exact fun hboth =>
        Bool.rec
          (fun b =>
            Eq Bool b (p a) →
            And (List.Mem x (List.cons α a tail)) (Eq Bool (p x) Bool.true) →
            List.Mem x (List.filterStep a (List.filterBool p tail) b))
          -- TRUE branch (b=true): result = cons a (filterBool tail), show x ∈ it
          (fun _heqT hb =>
            Or.elim (Eq α x a) (List.Mem x tail)
              (List.Mem x (List.filterStep a (List.filterBool p tail) Bool.true))
              (And.left (List.Mem x (List.cons α a tail)) (Eq Bool (p x) Bool.true) hb)
              (fun hxa => Or.inl (Eq α x a) (List.Mem x (List.filterBool p tail)) hxa)
              (fun ht =>
                Or.inr (Eq α x a) (List.Mem x (List.filterBool p tail))
                  (ih (And.intro (List.Mem x tail) (Eq Bool (p x) Bool.true)
                    ht
                    (And.right (List.Mem x (List.cons α a tail))
                      (Eq Bool (p x) Bool.true) hb)))))
          -- FALSE branch (b=false): result = filterBool tail, show x ∈ it
          -- x ∈ cons a tail and p x = true; if x=a then p x = p a = false, contradiction
          (fun heqF hb =>
            ih (And.intro (List.Mem x tail) (Eq Bool (p x) Bool.true)
              (Or.elim (Eq α x a) (List.Mem x tail) (List.Mem x tail)
                (And.left (List.Mem x (List.cons α a tail)) (Eq Bool (p x) Bool.true) hb)
                (fun hxa =>
                  False.elim (List.Mem x tail)
                    (Bool.false_ne_true
                      (Eq.trans Bool Bool.false (p x) Bool.true
                        (Eq.trans Bool Bool.false (p a) (p x)
                          heqF
                          (congrArg α Bool p a x (Eq.symm α x a hxa)))
                        (And.right (List.Mem x (List.cons α a tail))
                          (Eq Bool (p x) Bool.true) hb))))
                (fun ht => ht))
              (And.right (List.Mem x (List.cons α a tail)) (Eq Bool (p x) Bool.true) hb)))
          (p a) (Eq.refl Bool (p a)) hboth

theorem List.mem_filterBool_iff {α : Type} (p : α → Bool)
    (x : α) (xs : List α) :
    Iff (List.Mem x (List.filterBool p xs))
      (And (List.Mem x xs) (Eq Bool (p x) Bool.true)) :=
  Iff.intro
    (List.Mem x (List.filterBool p xs))
    (And (List.Mem x xs) (Eq Bool (p x) Bool.true))
    (fun hx =>
      And.intro (List.Mem x xs) (Eq Bool (p x) Bool.true)
        (List.mem_filterBool_subset p x xs hx)
        (List.mem_filterBool_to_pred p x xs hx))
    (List.mem_filterBool_of_mem_and_pred p x xs)

theorem Finset.mem_filter_iff {α : Type} (p : α → Bool)
    (x : α) (s : Finset α) :
    Iff (Finset.mem x (Finset.filter p s))
      (And (Finset.mem x s) (Eq Bool (p x) Bool.true)) :=
  List.mem_filterBool_iff p x (Finset.elements s)

theorem Finset.filter_mono {α : Type} (p : α → Bool)
    (s t : Finset α) (h : Finset.subset s t) :
    Finset.subset (Finset.filter p s) (Finset.filter p t) :=
  fun x hx =>
    Iff.mpr (Finset.mem x (Finset.filter p t))
      (And (Finset.mem x t) (Eq Bool (p x) Bool.true))
      (Finset.mem_filter_iff p x t)
      (And.intro (Finset.mem x t) (Eq Bool (p x) Bool.true)
        (h x (And.left (Finset.mem x s) (Eq Bool (p x) Bool.true)
          (Iff.mp (Finset.mem x (Finset.filter p s))
            (And (Finset.mem x s) (Eq Bool (p x) Bool.true))
            (Finset.mem_filter_iff p x s) hx)))
        (And.right (Finset.mem x s) (Eq Bool (p x) Bool.true)
          (Iff.mp (Finset.mem x (Finset.filter p s))
            (And (Finset.mem x s) (Eq Bool (p x) Bool.true))
            (Finset.mem_filter_iff p x s) hx)))

def Finset.decMem {α : Type} (D : DecidableEq α) (x : α)
    (s : Finset α) : Decidable (Finset.mem x s) :=
  List.decMem D x (Finset.elements s)

theorem Finset.mem_decidable {α : Type} (D : DecidableEq α)
    (x : α) (s : Finset α) :
    Or (Finset.mem x s) (Not (Finset.mem x s)) :=
  Decidable.complete (Finset.mem x s) (Finset.decMem D x s)

theorem List.mem_decidable {α : Type} (D : DecidableEq α) (x : α)
    (xs : List α) :
    Or (List.Mem x xs) (Not (List.Mem x xs)) :=
  Decidable.complete (List.Mem x xs) (List.decMem D x xs)

theorem List.mem_dedupStep_iff {α : Type} (a x : α) (ys : List α)
    (d : Decidable (List.Mem a ys)) :
    Iff (List.Mem x (List.dedupStep a ys d))
      (List.Mem x (List.cons α a ys)) :=
  Decidable.rec (List.Mem a ys)
    (fun d => Iff
      (List.Mem x (List.dedupStep a ys d))
      (List.Mem x (List.cons α a ys)))
    (fun ha => Iff.intro
      (List.Mem x ys)
      (List.Mem x (List.cons α a ys))
      (fun hx => Or.inr (Eq α x a) (List.Mem x ys) hx)
      (fun hx => Or.elim (Eq α x a) (List.Mem x ys)
        (List.Mem x ys) hx
        (fun hxa => Eq.rec α (fun z => List.Mem z ys)
          a x ha (Eq.symm α x a hxa))
        (fun htail => htail)))
    (fun hn => Iff.intro
      (List.Mem x (List.cons α a ys))
      (List.Mem x (List.cons α a ys))
      (fun hx => hx)
      (fun hx => hx))
    d

theorem List.mem_dedup_iff {α : Type} (D : DecidableEq α) (x : α)
    (xs : List α) :
    Iff (List.Mem x (List.dedup D xs)) (List.Mem x xs) := by
  induction xs with
  | nil => exact Iff.intro (List.Mem x (List.nil α))
      (List.Mem x (List.nil α)) (fun h => h) (fun h => h)
  | cons a tail ih =>
      exact Iff.intro
        (List.Mem x (List.dedup D (List.cons α a tail)))
        (List.Mem x (List.cons α a tail))
        (fun hx =>
          Or.elim (Eq α x a) (List.Mem x (List.dedup D tail))
            (List.Mem x (List.cons α a tail))
            (Iff.mp
              (List.Mem x (List.dedupStep a (List.dedup D tail)
                (List.decMem D a (List.dedup D tail))))
              (List.Mem x (List.cons α a (List.dedup D tail)))
              (List.mem_dedupStep_iff a x (List.dedup D tail)
                (List.decMem D a (List.dedup D tail))) hx)
            (fun hxa => Or.inl (Eq α x a) (List.Mem x tail) hxa)
            (fun htail => Or.inr (Eq α x a) (List.Mem x tail)
              (Iff.mp (List.Mem x (List.dedup D tail))
                (List.Mem x tail) ih htail)))
        (fun hx =>
          Or.elim (Eq α x a) (List.Mem x tail)
            (List.Mem x (List.dedup D (List.cons α a tail))) hx
            (fun hxa => Iff.mpr
              (List.Mem x (List.dedupStep a (List.dedup D tail)
                (List.decMem D a (List.dedup D tail))))
              (List.Mem x (List.cons α a (List.dedup D tail)))
              (List.mem_dedupStep_iff a x (List.dedup D tail)
                (List.decMem D a (List.dedup D tail)))
              (Or.inl (Eq α x a) (List.Mem x (List.dedup D tail)) hxa))
            (fun htail => Iff.mpr
              (List.Mem x (List.dedupStep a (List.dedup D tail)
                (List.decMem D a (List.dedup D tail))))
              (List.Mem x (List.cons α a (List.dedup D tail)))
              (List.mem_dedupStep_iff a x (List.dedup D tail)
                (List.decMem D a (List.dedup D tail)))
              (Or.inr (Eq α x a) (List.Mem x (List.dedup D tail))
                (Iff.mpr (List.Mem x (List.dedup D tail))
                  (List.Mem x tail) ih htail))))

theorem Finset.mem_union_iff {α : Type} (D : DecidableEq α)
    (x : α) (s t : Finset α) :
    Iff (Finset.mem x (Finset.union D s t))
      (Or (Finset.mem x s) (Finset.mem x t)) :=
  Iff.intro
    (Finset.mem x (Finset.union D s t))
    (Or (Finset.mem x s) (Finset.mem x t))
    (fun hx =>
      Iff.mp
        (List.Mem x (List.append (Finset.elements s) (Finset.elements t)))
        (Or (List.Mem x (Finset.elements s))
          (List.Mem x (Finset.elements t)))
        (List.mem_append x (Finset.elements s) (Finset.elements t))
        (Iff.mp
          (List.Mem x (List.dedup D
            (List.append (Finset.elements s) (Finset.elements t))))
          (List.Mem x (List.append (Finset.elements s) (Finset.elements t)))
          (List.mem_dedup_iff D x
            (List.append (Finset.elements s) (Finset.elements t))) hx))
    (fun hx =>
      Iff.mpr
        (List.Mem x (List.dedup D
          (List.append (Finset.elements s) (Finset.elements t))))
        (List.Mem x (List.append (Finset.elements s) (Finset.elements t)))
        (List.mem_dedup_iff D x
          (List.append (Finset.elements s) (Finset.elements t)))
        (Iff.mpr
          (List.Mem x (List.append (Finset.elements s) (Finset.elements t)))
          (Or (List.Mem x (Finset.elements s))
            (List.Mem x (Finset.elements t)))
          (List.mem_append x (Finset.elements s) (Finset.elements t)) hx))

theorem Finset.union_mono {α : Type} (D : DecidableEq α)
    (s s' t t' : Finset α) (hs : Finset.subset s s')
    (ht : Finset.subset t t') :
    Finset.subset (Finset.union D s t) (Finset.union D s' t') :=
  fun x hx =>
    Iff.mpr
      (Finset.mem x (Finset.union D s' t'))
      (Or (Finset.mem x s') (Finset.mem x t'))
      (Finset.mem_union_iff D x s' t')
      (Or.elim (Finset.mem x s) (Finset.mem x t)
        (Or (Finset.mem x s') (Finset.mem x t'))
        (Iff.mp (Finset.mem x (Finset.union D s t))
          (Or (Finset.mem x s) (Finset.mem x t))
          (Finset.mem_union_iff D x s t) hx)
        (fun hxs => Or.inl (Finset.mem x s') (Finset.mem x t') (hs x hxs))
        (fun hxt => Or.inr (Finset.mem x s') (Finset.mem x t') (ht x hxt)))

theorem Finset.union_comm_mem {α : Type} (D : DecidableEq α)
    (x : α) (s t : Finset α) :
    Iff (Finset.mem x (Finset.union D s t))
      (Finset.mem x (Finset.union D t s)) :=
  Iff.intro
    (Finset.mem x (Finset.union D s t))
    (Finset.mem x (Finset.union D t s))
    (fun h =>
      Iff.mpr
        (Finset.mem x (Finset.union D t s))
        (Or (Finset.mem x t) (Finset.mem x s))
        (Finset.mem_union_iff D x t s)
        (Or.elim (Finset.mem x s) (Finset.mem x t)
          (Or (Finset.mem x t) (Finset.mem x s))
          (Iff.mp (Finset.mem x (Finset.union D s t))
            (Or (Finset.mem x s) (Finset.mem x t))
            (Finset.mem_union_iff D x s t) h)
          (fun hs => Or.inr (Finset.mem x t) (Finset.mem x s) hs)
          (fun ht => Or.inl (Finset.mem x t) (Finset.mem x s) ht)))
    (fun h =>
      Iff.mpr
        (Finset.mem x (Finset.union D s t))
        (Or (Finset.mem x s) (Finset.mem x t))
        (Finset.mem_union_iff D x s t)
        (Or.elim (Finset.mem x t) (Finset.mem x s)
          (Or (Finset.mem x s) (Finset.mem x t))
          (Iff.mp (Finset.mem x (Finset.union D t s))
            (Or (Finset.mem x t) (Finset.mem x s))
            (Finset.mem_union_iff D x t s) h)
          (fun ht => Or.inr (Finset.mem x s) (Finset.mem x t) ht)
          (fun hs => Or.inl (Finset.mem x s) (Finset.mem x t) hs)))

theorem Finset.subset_union_left {α : Type} (D : DecidableEq α)
    (s t : Finset α) : Finset.subset s (Finset.union D s t) :=
  fun x hx => Iff.mpr (Finset.mem x (Finset.union D s t))
    (Or (Finset.mem x s) (Finset.mem x t))
    (Finset.mem_union_iff D x s t)
    (Or.inl (Finset.mem x s) (Finset.mem x t) hx)

theorem Finset.subset_union_right {α : Type} (D : DecidableEq α)
    (s t : Finset α) : Finset.subset t (Finset.union D s t) :=
  fun x ht => Iff.mpr (Finset.mem x (Finset.union D s t))
    (Or (Finset.mem x s) (Finset.mem x t))
    (Finset.mem_union_iff D x s t)
    (Or.inr (Finset.mem x s) (Finset.mem x t) ht)

theorem Finset.union_subset_iff {α : Type} (D : DecidableEq α)
    (s t u : Finset α) :
    Iff (Finset.subset (Finset.union D s t) u)
      (And (Finset.subset s u) (Finset.subset t u)) :=
  Iff.intro
    (Finset.subset (Finset.union D s t) u)
    (And (Finset.subset s u) (Finset.subset t u))
    (fun h => And.intro (Finset.subset s u) (Finset.subset t u)
      (fun x hx => h x
        (Iff.mpr (Finset.mem x (Finset.union D s t))
          (Or (Finset.mem x s) (Finset.mem x t))
          (Finset.mem_union_iff D x s t)
          (Or.inl (Finset.mem x s) (Finset.mem x t) hx)))
      (fun x ht => h x
        (Iff.mpr (Finset.mem x (Finset.union D s t))
          (Or (Finset.mem x s) (Finset.mem x t))
          (Finset.mem_union_iff D x s t)
          (Or.inr (Finset.mem x s) (Finset.mem x t) ht))))
    (fun h x hx =>
      Or.elim (Finset.mem x s) (Finset.mem x t) (Finset.mem x u)
        (Iff.mp (Finset.mem x (Finset.union D s t))
          (Or (Finset.mem x s) (Finset.mem x t))
          (Finset.mem_union_iff D x s t) hx)
        (And.left (Finset.subset s u) (Finset.subset t u) h x)
        (And.right (Finset.subset s u) (Finset.subset t u) h x))

theorem Iff.trans (p q r : Prop) (hpq : Iff p q) (hqr : Iff q r) :
    Iff p r :=
  Iff.intro p r
    (fun hp => Iff.mp q r hqr (Iff.mp p q hpq hp))
    (fun hr => Iff.mpr p q hpq (Iff.mpr q r hqr hr))

theorem Iff.symm (p q : Prop) (h : Iff p q) : Iff q p :=
  Iff.intro q p (Iff.mpr p q h) (Iff.mp p q h)

theorem Or.assoc (p q r : Prop) :
    Iff (Or (Or p q) r) (Or p (Or q r)) :=
  Iff.intro
    (Or (Or p q) r)
    (Or p (Or q r))
    (fun h => Or.elim (Or p q) r (Or p (Or q r)) h
      (fun hpq => Or.elim p q (Or p (Or q r)) hpq
        (fun hp => Or.inl p (Or q r) hp)
        (fun hq => Or.inr p (Or q r) (Or.inl q r hq)))
      (fun hr => Or.inr p (Or q r) (Or.inr q r hr)))
    (fun h => Or.elim p (Or q r) (Or (Or p q) r) h
      (fun hp => Or.inl (Or p q) r (Or.inl p q hp))
      (fun hqr => Or.elim q r (Or (Or p q) r) hqr
        (fun hq => Or.inl (Or p q) r (Or.inr p q hq))
        (fun hr => Or.inr (Or p q) r hr)))

theorem Finset.mem_union3_left_iff {α : Type} (D : DecidableEq α)
    (x : α) (s t u : Finset α) :
    Iff (Finset.mem x (Finset.union D (Finset.union D s t) u))
      (Or (Or (Finset.mem x s) (Finset.mem x t)) (Finset.mem x u)) :=
  Iff.trans
    (Finset.mem x (Finset.union D (Finset.union D s t) u))
    (Or (Finset.mem x (Finset.union D s t)) (Finset.mem x u))
    (Or (Or (Finset.mem x s) (Finset.mem x t)) (Finset.mem x u))
    (Finset.mem_union_iff D x (Finset.union D s t) u)
    (Iff.intro
      (Or (Finset.mem x (Finset.union D s t)) (Finset.mem x u))
      (Or (Or (Finset.mem x s) (Finset.mem x t)) (Finset.mem x u))
      (fun h => Or.elim (Finset.mem x (Finset.union D s t))
        (Finset.mem x u)
        (Or (Or (Finset.mem x s) (Finset.mem x t)) (Finset.mem x u)) h
        (fun hst => Or.inl (Or (Finset.mem x s) (Finset.mem x t))
          (Finset.mem x u)
          (Iff.mp (Finset.mem x (Finset.union D s t))
            (Or (Finset.mem x s) (Finset.mem x t))
            (Finset.mem_union_iff D x s t) hst))
        (fun hu => Or.inr (Or (Finset.mem x s) (Finset.mem x t))
          (Finset.mem x u) hu))
      (fun h => Or.elim (Or (Finset.mem x s) (Finset.mem x t))
        (Finset.mem x u)
        (Or (Finset.mem x (Finset.union D s t)) (Finset.mem x u)) h
        (fun hst => Or.inl (Finset.mem x (Finset.union D s t))
          (Finset.mem x u)
          (Iff.mpr (Finset.mem x (Finset.union D s t))
            (Or (Finset.mem x s) (Finset.mem x t))
            (Finset.mem_union_iff D x s t) hst))
        (fun hu => Or.inr (Finset.mem x (Finset.union D s t))
          (Finset.mem x u) hu)))

theorem Finset.mem_union3_right_iff {α : Type} (D : DecidableEq α)
    (x : α) (s t u : Finset α) :
    Iff (Finset.mem x (Finset.union D s (Finset.union D t u)))
      (Or (Finset.mem x s) (Or (Finset.mem x t) (Finset.mem x u))) :=
  Iff.trans
    (Finset.mem x (Finset.union D s (Finset.union D t u)))
    (Or (Finset.mem x s) (Finset.mem x (Finset.union D t u)))
    (Or (Finset.mem x s) (Or (Finset.mem x t) (Finset.mem x u)))
    (Finset.mem_union_iff D x s (Finset.union D t u))
    (Iff.intro
      (Or (Finset.mem x s) (Finset.mem x (Finset.union D t u)))
      (Or (Finset.mem x s) (Or (Finset.mem x t) (Finset.mem x u)))
      (fun h => Or.elim (Finset.mem x s)
        (Finset.mem x (Finset.union D t u))
        (Or (Finset.mem x s) (Or (Finset.mem x t) (Finset.mem x u))) h
        (fun hs => Or.inl (Finset.mem x s)
          (Or (Finset.mem x t) (Finset.mem x u)) hs)
        (fun htu => Or.inr (Finset.mem x s)
          (Or (Finset.mem x t) (Finset.mem x u))
          (Iff.mp (Finset.mem x (Finset.union D t u))
            (Or (Finset.mem x t) (Finset.mem x u))
            (Finset.mem_union_iff D x t u) htu)))
      (fun h => Or.elim (Finset.mem x s)
        (Or (Finset.mem x t) (Finset.mem x u))
        (Or (Finset.mem x s) (Finset.mem x (Finset.union D t u))) h
        (fun hs => Or.inl (Finset.mem x s)
          (Finset.mem x (Finset.union D t u)) hs)
        (fun htu => Or.inr (Finset.mem x s)
          (Finset.mem x (Finset.union D t u))
          (Iff.mpr (Finset.mem x (Finset.union D t u))
            (Or (Finset.mem x t) (Finset.mem x u))
            (Finset.mem_union_iff D x t u) htu))))

theorem Finset.union_assoc_mem {α : Type} (D : DecidableEq α)
    (x : α) (s t u : Finset α) :
    Iff (Finset.mem x (Finset.union D (Finset.union D s t) u))
      (Finset.mem x (Finset.union D s (Finset.union D t u))) :=
  Iff.trans
    (Finset.mem x (Finset.union D (Finset.union D s t) u))
    (Or (Or (Finset.mem x s) (Finset.mem x t)) (Finset.mem x u))
    (Finset.mem x (Finset.union D s (Finset.union D t u)))
    (Finset.mem_union3_left_iff D x s t u)
    (Iff.trans
      (Or (Or (Finset.mem x s) (Finset.mem x t)) (Finset.mem x u))
      (Or (Finset.mem x s) (Or (Finset.mem x t) (Finset.mem x u)))
      (Finset.mem x (Finset.union D s (Finset.union D t u)))
      (Or.assoc (Finset.mem x s) (Finset.mem x t) (Finset.mem x u))
      (Iff.symm
        (Finset.mem x (Finset.union D s (Finset.union D t u)))
        (Or (Finset.mem x s) (Or (Finset.mem x t) (Finset.mem x u)))
        (Finset.mem_union3_right_iff D x s t u)))

def Bool.decEq (a b : Bool) : Decidable (Eq Bool a b) :=
  Bool.recType (fun a => (b : Bool) → Decidable (Eq Bool a b))
    (fun b => Bool.recType (fun b => Decidable (Eq Bool Bool.true b))
      (Decidable.isTrue (Eq Bool Bool.true Bool.true)
        (Eq.refl Bool Bool.true))
      (Decidable.isFalse (Eq Bool Bool.true Bool.false)
        Bool.true_ne_false)
      b)
    (fun b => Bool.recType (fun b => Decidable (Eq Bool Bool.false b))
      (Decidable.isFalse (Eq Bool Bool.false Bool.true)
        Bool.false_ne_true)
      (Decidable.isTrue (Eq Bool Bool.false Bool.false)
        (Eq.refl Bool Bool.false))
      b)
    a b

instance BoolDecidableEq : DecidableEq Bool :=
  DecidableEq.mk Bool Bool.decEq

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
  Subtype.mk (List Bool)
    (fun xs => And (List.Nodup xs) ((b : Bool) → List.Mem b xs))
    Bool.elements
    (And.intro (List.Nodup Bool.elements)
      ((b : Bool) → List.Mem b Bool.elements)
      Bool.elements_nodup Bool.elements_complete)

def Bool.card : Nat := Fintype.card Bool

#eval Bool.card
#eval Bool.toNat Bool.true
#eval Bool.toNat Bool.false

theorem Bool.card_eq_two : Eq Nat Bool.card 2 := rfl

inductive Unit where {
  unit : Unit
}

theorem Unit.eq_unit (x : Unit) : Eq Unit x Unit.unit :=
  Unit.rec (fun x => Eq Unit x Unit.unit)
    (Eq.refl Unit Unit.unit) x

theorem Unit.eq (x y : Unit) : Eq Unit x y :=
  Eq.trans Unit x Unit.unit y (Unit.eq_unit x)
    (Eq.symm Unit y Unit.unit (Unit.eq_unit y))

def Unit.decEq (x y : Unit) : Decidable (Eq Unit x y) :=
  Decidable.isTrue (Eq Unit x y) (Unit.eq x y)

instance UnitDecidableEq : DecidableEq Unit :=
  DecidableEq.mk Unit Unit.decEq


def Unit.elements : List Unit :=
  List.cons Unit Unit.unit (List.nil Unit)

theorem Unit.elements_nodup : List.Nodup Unit.elements :=
  And.intro (Not (List.Mem Unit.unit (List.nil Unit)))
    (List.Nodup (List.nil Unit))
    (fun h => h)
    (fun p hp => hp)

theorem Unit.elements_complete (x : Unit) : List.Mem x Unit.elements :=
  by induction x with
  | unit => exact Or.inl (Eq Unit Unit.unit Unit.unit)
      (List.Mem Unit.unit (List.nil Unit))
      (Eq.refl Unit Unit.unit)

instance UnitFintype : Fintype Unit :=
  Subtype.mk (List Unit)
    (fun xs => And (List.Nodup xs) ((x : Unit) → List.Mem x xs))
    Unit.elements
    (And.intro (List.Nodup Unit.elements)
      ((x : Unit) → List.Mem x Unit.elements)
      Unit.elements_nodup Unit.elements_complete)

def Unit.card : Nat := Fintype.card Unit

#eval Unit.card

theorem Unit.card_eq_one : Eq Nat Unit.card 1 := rfl

def OptionUnit.toNat (o : Option Unit) : Nat :=
  match o with
  | Option.none => 0
  | Option.some u => 1

theorem OptionUnit.none_ne_some (u : Unit) :
    Not (Eq (Option Unit) (Option.none Unit) (Option.some Unit u)) :=
  fun h => Nat.succ_ne_zero 0
    (Eq.symm Nat 0 1
      (congrArg (Option Unit) Nat OptionUnit.toNat
        (Option.none Unit) (Option.some Unit u) h))

theorem OptionUnit.some_ne_none (x : Unit) :
    Not (Eq (Option Unit) (Option.some Unit x) (Option.none Unit)) :=
  fun h => OptionUnit.none_ne_some x
    (Eq.symm (Option Unit) (Option.some Unit x) (Option.none Unit) h)

def OptionUnit.decEq (x y : Option Unit) : Decidable (Eq (Option Unit) x y) :=
  Option.recType Unit
    (fun x => (y : Option Unit) → Decidable (Eq (Option Unit) x y))
    (fun y => Option.recType Unit
      (fun y => Decidable (Eq (Option Unit) (Option.none Unit) y))
      (Decidable.isTrue
        (Eq (Option Unit) (Option.none Unit) (Option.none Unit))
        (Eq.refl (Option Unit) (Option.none Unit)))
      (fun u => Decidable.isFalse
        (Eq (Option Unit) (Option.none Unit) (Option.some Unit u))
        (OptionUnit.none_ne_some u))
      y)
    (fun u y => Option.recType Unit
      (fun y => Decidable (Eq (Option Unit) (Option.some Unit u) y))
      (Decidable.isFalse
        (Eq (Option Unit) (Option.some Unit u) (Option.none Unit))
        (OptionUnit.some_ne_none u))
      (fun v => Decidable.isTrue
        (Eq (Option Unit) (Option.some Unit u) (Option.some Unit v))
        (congrArg Unit (Option Unit) (Option.some Unit) u v (Unit.eq u v)))
      y)
    x y

instance OptionUnitDecidableEq : DecidableEq (Option Unit) :=
  DecidableEq.mk (Option Unit) OptionUnit.decEq

#eval Bool.decEq Bool.true Bool.false
#eval Unit.decEq Unit.unit Unit.unit
#eval OptionUnit.decEq (Option.none Unit) (Option.some Unit Unit.unit)


def OptionUnit.elements : List (Option Unit) :=
  List.cons (Option Unit) (Option.none Unit)
    (List.cons (Option Unit) (Option.some Unit Unit.unit)
      (List.nil (Option Unit)))

theorem OptionUnit.elements_nodup : List.Nodup OptionUnit.elements :=
  And.intro
    (Not (List.Mem (Option.none Unit)
      (List.cons (Option Unit) (Option.some Unit Unit.unit)
        (List.nil (Option Unit)))))
    (List.Nodup
      (List.cons (Option Unit) (Option.some Unit Unit.unit)
        (List.nil (Option Unit))))
    (fun h => Or.elim
      (Eq (Option Unit) (Option.none Unit) (Option.some Unit Unit.unit))
      False False h (OptionUnit.none_ne_some Unit.unit) (fun hf => hf))
    (And.intro
      (Not (List.Mem (Option.some Unit Unit.unit) (List.nil (Option Unit))))
      (List.Nodup (List.nil (Option Unit)))
      (fun h => h)
      (fun p hp => hp))

theorem OptionUnit.elements_complete (o : Option Unit) :
    List.Mem o OptionUnit.elements :=
  by induction o with
  | none => exact Or.inl
      (Eq (Option Unit) (Option.none Unit) (Option.none Unit))
      (List.Mem (Option.none Unit)
        (List.cons (Option Unit) (Option.some Unit Unit.unit)
          (List.nil (Option Unit))))
      (Eq.refl (Option Unit) (Option.none Unit))
  | some u => induction u with
    | unit => exact Or.inr
        (Eq (Option Unit) (Option.some Unit Unit.unit) (Option.none Unit))
        (List.Mem (Option.some Unit Unit.unit)
          (List.cons (Option Unit) (Option.some Unit Unit.unit)
            (List.nil (Option Unit))))
        (Or.inl
          (Eq (Option Unit) (Option.some Unit Unit.unit)
            (Option.some Unit Unit.unit))
          False
          (Eq.refl (Option Unit) (Option.some Unit Unit.unit)))

instance OptionUnitFintype : Fintype (Option Unit) :=
  Subtype.mk (List (Option Unit))
    (fun xs => And (List.Nodup xs)
      ((o : Option Unit) → List.Mem o xs))
    OptionUnit.elements
    (And.intro (List.Nodup OptionUnit.elements)
      ((o : Option Unit) → List.Mem o OptionUnit.elements)
      OptionUnit.elements_nodup OptionUnit.elements_complete)

def OptionUnit.card : Nat := Fintype.card (Option Unit)

#eval OptionUnit.card

theorem OptionUnit.card_eq_two : Eq Nat OptionUnit.card 2 := rfl

#eval List.length (List.dedup BoolDecidableEq
  (List.cons Bool Bool.true
    (List.cons Bool Bool.false (List.cons Bool Bool.true (List.nil Bool)))))

theorem Bool.dedup_removes_duplicate :
    Eq Nat
      (List.length (List.dedup BoolDecidableEq
        (List.cons Bool Bool.true
          (List.cons Bool Bool.false
            (List.cons Bool Bool.true (List.nil Bool))))))
      2 := rfl

def Bool.all : Finset Bool :=
  Finset.union BoolDecidableEq
    (Finset.singleton Bool.true) (Finset.singleton Bool.false)

#eval Finset.card Bool.all

theorem Bool.all_card : Eq Nat (Finset.card Bool.all) 2 := rfl

def Bool.all_with_duplicate : Finset Bool :=
  Finset.union BoolDecidableEq Bool.all (Finset.singleton Bool.true)

#eval Finset.card Bool.all_with_duplicate

theorem Bool.all_with_duplicate_card :
    Eq Nat (Finset.card Bool.all_with_duplicate) 2 := rfl

def Bool.true_only : Finset Bool :=
  Finset.filter (fun b => b) Bool.all

#eval Finset.card Bool.true_only

theorem Bool.true_only_card : Eq Nat (Finset.card Bool.true_only) 1 := rfl

theorem Bool.true_mem_true_only :
    Finset.mem Bool.true Bool.true_only :=
  Or.inl (Eq Bool Bool.true Bool.true)
    (List.Mem Bool.true (List.nil Bool))
    (Eq.refl Bool Bool.true)
