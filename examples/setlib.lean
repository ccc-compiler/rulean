-- Sets are predicates.  Since function extensionality is not available,
-- extensional equality is stated pointwise as an iff.

def Set (α : Type) : Type := α → Prop

def Set.mem {α : Type} (s : Set α) (x : α) : Prop := s x

def Set.empty {α : Type} : Set α := fun _ => False

def Set.univ {α : Type} : Set α := fun _ => True

def Set.inter {α : Type} (s t : Set α) : Set α :=
  fun x => And (Set.mem s x) (Set.mem t x)

def Set.union {α : Type} (s t : Set α) : Set α :=
  fun x => Or (Set.mem s x) (Set.mem t x)

def Set.subset {α : Type} (s t : Set α) : Prop :=
  (x : α) → Set.mem s x → Set.mem t x

def Set.ExtensionalEq {α : Type} (s t : Set α) : Prop :=
  (x : α) → Iff (Set.mem s x) (Set.mem t x)

theorem Set.mem_empty {α : Type} (x : α) : Iff (Set.mem Set.empty x) False :=
  Iff.intro (Set.mem Set.empty x) False (fun h => h) (fun h => h)

theorem Set.mem_univ {α : Type} (x : α) : Iff (Set.mem Set.univ x) True :=
  Iff.intro (Set.mem Set.univ x) True (fun h => h) (fun h => h)

theorem Set.mem_inter {α : Type} (s t : Set α) (x : α) :
    Iff (Set.mem (Set.inter s t) x) (And (Set.mem s x) (Set.mem t x)) :=
  Iff.intro
    (Set.mem (Set.inter s t) x)
    (And (Set.mem s x) (Set.mem t x))
    (fun h => h)
    (fun h => h)

theorem Set.mem_union {α : Type} (s t : Set α) (x : α) :
    Iff (Set.mem (Set.union s t) x) (Or (Set.mem s x) (Set.mem t x)) :=
  Iff.intro
    (Set.mem (Set.union s t) x)
    (Or (Set.mem s x) (Set.mem t x))
    (fun h => h)
    (fun h => h)

theorem Set.subset_refl {α : Type} (s : Set α) : Set.subset s s :=
  fun _ h => h

theorem Set.subset_trans {α : Type} (s t u : Set α)
    (hst : Set.subset s t) (htu : Set.subset t u) : Set.subset s u :=
  fun x hx => htu x (hst x hx)

theorem Set.empty_subset {α : Type} (s : Set α) : Set.subset Set.empty s :=
  fun x hx => False.elim (Set.mem s x) hx

theorem Set.subset_univ {α : Type} (s : Set α) : Set.subset s Set.univ :=
  fun _ _ => fun p hp => hp

theorem Set.inter_subset_left {α : Type} (s t : Set α) :
    Set.subset (Set.inter s t) s :=
  fun x h => And.left (Set.mem s x) (Set.mem t x) h

theorem Set.inter_subset_right {α : Type} (s t : Set α) :
    Set.subset (Set.inter s t) t :=
  fun x h => And.right (Set.mem s x) (Set.mem t x) h

theorem Set.subset_inter {α : Type} (s t u : Set α)
    (hs : Set.subset s t) (ht : Set.subset s u) : Set.subset s (Set.inter t u) :=
  fun x hx => And.intro (Set.mem t x) (Set.mem u x) (hs x hx) (ht x hx)

theorem Set.subset_union_left {α : Type} (s t : Set α) :
    Set.subset s (Set.union s t) :=
  fun x hx => Or.inl (Set.mem s x) (Set.mem t x) hx

theorem Set.subset_union_right {α : Type} (s t : Set α) :
    Set.subset t (Set.union s t) :=
  fun x hx => Or.inr (Set.mem s x) (Set.mem t x) hx

theorem Set.union_le {α : Type} (s t u : Set α)
    (hs : Set.subset s u) (ht : Set.subset t u) :
    Set.subset (Set.union s t) u :=
  fun x h => Or.elim (Set.mem s x) (Set.mem t x) (Set.mem u x) h (hs x) (ht x)

theorem Set.inter_comm {α : Type} (s t : Set α) :
    Set.ExtensionalEq (Set.inter s t) (Set.inter t s) :=
  fun x => Iff.intro
    (Set.mem (Set.inter s t) x)
    (Set.mem (Set.inter t s) x)
    (fun h => And.intro (Set.mem t x) (Set.mem s x)
      (And.right (Set.mem s x) (Set.mem t x) h)
      (And.left (Set.mem s x) (Set.mem t x) h))
    (fun h => And.intro (Set.mem s x) (Set.mem t x)
      (And.right (Set.mem t x) (Set.mem s x) h)
      (And.left (Set.mem t x) (Set.mem s x) h))

theorem Set.union_comm {α : Type} (s t : Set α) :
    Set.ExtensionalEq (Set.union s t) (Set.union t s) :=
  fun x => Iff.intro
    (Set.mem (Set.union s t) x)
    (Set.mem (Set.union t s) x)
    (fun h => Or.elim (Set.mem s x) (Set.mem t x) (Set.mem (Set.union t s) x) h
      (fun hs => Or.inr (Set.mem t x) (Set.mem s x) hs)
      (fun ht => Or.inl (Set.mem t x) (Set.mem s x) ht))
    (fun h => Or.elim (Set.mem t x) (Set.mem s x) (Set.mem (Set.union s t) x) h
      (fun ht => Or.inr (Set.mem s x) (Set.mem t x) ht)
      (fun hs => Or.inl (Set.mem s x) (Set.mem t x) hs))
