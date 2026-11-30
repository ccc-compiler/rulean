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

def Set.compl {α : Type} (s : Set α) : Set α :=
  fun x => Not (Set.mem s x)

def Set.diff {α : Type} (s t : Set α) : Set α :=
  Set.inter s (Set.compl t)

def Set.preimage {α β : Type} (f : α → β) (s : Set β) : Set α :=
  fun x => Set.mem s (f x)

def Set.image {α β : Type} (f : α → β) (s : Set α) : Set β :=
  fun y => Exists α (fun x => And (Set.mem s x) (Eq β (f x) y))

def Set.subset {α : Type} (s t : Set α) : Prop :=
  (x : α) → Set.mem s x → Set.mem t x

def Set.ExtensionalEq {α : Type} (s t : Set α) : Prop :=
  (x : α) → Iff (Set.mem s x) (Set.mem t x)

def Set.Disjoint {α : Type} (s t : Set α) : Prop :=
  (x : α) → Not (And (Set.mem s x) (Set.mem t x))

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

theorem Set.mem_compl {α : Type} (s : Set α) (x : α) :
    Iff (Set.mem (Set.compl s) x) (Not (Set.mem s x)) :=
  Iff.intro (Set.mem (Set.compl s) x) (Not (Set.mem s x)) (fun h => h) (fun h => h)

theorem Set.mem_diff {α : Type} (s t : Set α) (x : α) :
    Iff (Set.mem (Set.diff s t) x)
      (And (Set.mem s x) (Not (Set.mem t x))) :=
  Iff.intro
    (Set.mem (Set.diff s t) x)
    (And (Set.mem s x) (Not (Set.mem t x)))
    (fun h => And.intro (Set.mem s x) (Not (Set.mem t x))
      (And.left (Set.mem s x) (Set.mem (Set.compl t) x) h)
      (And.right (Set.mem s x) (Set.mem (Set.compl t) x) h))
    (fun h => And.intro (Set.mem s x) (Set.mem (Set.compl t) x)
      (And.left (Set.mem s x) (Not (Set.mem t x)) h)
      (And.right (Set.mem s x) (Not (Set.mem t x)) h))

theorem Set.mem_preimage {α β : Type} (f : α → β) (s : Set β) (x : α) :
    Iff (Set.mem (Set.preimage f s) x) (Set.mem s (f x)) :=
  Iff.intro (Set.mem (Set.preimage f s) x) (Set.mem s (f x)) (fun h => h) (fun h => h)

theorem Set.mem_image {α β : Type} (f : α → β) (s : Set α) (y : β) :
    Iff (Set.mem (Set.image f s) y)
      (Exists α (fun x => And (Set.mem s x) (Eq β (f x) y))) :=
  Iff.intro
    (Set.mem (Set.image f s) y)
    (Exists α (fun x => And (Set.mem s x) (Eq β (f x) y)))
    (fun h => h)
    (fun h => h)

theorem Set.image_intro {α β : Type} (f : α → β) (s : Set α) (x : α)
    (hx : Set.mem s x) : Set.mem (Set.image f s) (f x) :=
  Exists.intro α (fun y => And (Set.mem s y) (Eq β (f y) (f x))) x
    (And.intro (Set.mem s x) (Eq β (f x) (f x)) hx (Eq.refl β (f x)))

theorem Set.subset_refl {α : Type} (s : Set α) : Set.subset s s :=
  fun _ h => h

theorem Set.subset_trans {α : Type} (s t u : Set α)
    (hst : Set.subset s t) (htu : Set.subset t u) : Set.subset s u :=
  fun x hx => htu x (hst x hx)

theorem Set.subset_antisymm {α : Type} (s t : Set α)
    (hst : Set.subset s t) (hts : Set.subset t s) : Set.ExtensionalEq s t :=
  fun x => Iff.intro (Set.mem s x) (Set.mem t x) (hst x) (hts x)

theorem Set.preimage_subset {α β : Type} (f : α → β) (s t : Set β)
    (hst : Set.subset s t) :
    Set.subset (Set.preimage f s) (Set.preimage f t) :=
  fun x hx => hst (f x) hx

theorem Set.image_subset {α β : Type} (f : α → β) (s t : Set α)
    (hst : Set.subset s t) : Set.subset (Set.image f s) (Set.image f t) :=
  fun y h => Exists.elim α
    (fun x => And (Set.mem s x) (Eq β (f x) y))
    (Set.mem (Set.image f t) y) h
    (fun x hx => Exists.intro α
      (fun z => And (Set.mem t z) (Eq β (f z) y)) x
      (And.intro (Set.mem t x) (Eq β (f x) y)
        (hst x (And.left (Set.mem s x) (Eq β (f x) y) hx))
        (And.right (Set.mem s x) (Eq β (f x) y) hx)))

theorem Set.preimage_inter {α β : Type} (f : α → β) (s t : Set β) :
    Set.ExtensionalEq (Set.preimage f (Set.inter s t))
      (Set.inter (Set.preimage f s) (Set.preimage f t)) :=
  fun x => Iff.intro
    (Set.mem (Set.preimage f (Set.inter s t)) x)
    (Set.mem (Set.inter (Set.preimage f s) (Set.preimage f t)) x)
    (fun h => And.intro (Set.mem (Set.preimage f s) x)
      (Set.mem (Set.preimage f t) x)
      (And.left (Set.mem s (f x)) (Set.mem t (f x)) h)
      (And.right (Set.mem s (f x)) (Set.mem t (f x)) h))
    (fun h => And.intro (Set.mem s (f x)) (Set.mem t (f x))
      (And.left (Set.mem (Set.preimage f s) x) (Set.mem (Set.preimage f t) x) h)
      (And.right (Set.mem (Set.preimage f s) x) (Set.mem (Set.preimage f t) x) h))

theorem Set.preimage_union {α β : Type} (f : α → β) (s t : Set β) :
    Set.ExtensionalEq (Set.preimage f (Set.union s t))
      (Set.union (Set.preimage f s) (Set.preimage f t)) :=
  fun x => Iff.intro
    (Set.mem (Set.preimage f (Set.union s t)) x)
    (Set.mem (Set.union (Set.preimage f s) (Set.preimage f t)) x)
    (fun h => Or.elim (Set.mem s (f x)) (Set.mem t (f x))
      (Set.mem (Set.union (Set.preimage f s) (Set.preimage f t)) x) h
      (fun hs => Or.inl (Set.mem (Set.preimage f s) x)
        (Set.mem (Set.preimage f t) x) hs)
      (fun ht => Or.inr (Set.mem (Set.preimage f s) x)
        (Set.mem (Set.preimage f t) x) ht))
    (fun h => Or.elim (Set.mem (Set.preimage f s) x)
      (Set.mem (Set.preimage f t) x) (Set.mem (Set.preimage f (Set.union s t)) x) h
      (fun hs => Or.inl (Set.mem s (f x)) (Set.mem t (f x)) hs)
      (fun ht => Or.inr (Set.mem s (f x)) (Set.mem t (f x)) ht))

theorem Set.image_inter_subset {α β : Type} (f : α → β) (s t : Set α) :
    Set.subset (Set.image f (Set.inter s t))
      (Set.inter (Set.image f s) (Set.image f t)) :=
  fun y h => Exists.elim α
    (fun x => And (Set.mem (Set.inter s t) x) (Eq β (f x) y))
    (Set.mem (Set.inter (Set.image f s) (Set.image f t)) y) h
    (fun x hx => And.intro (Set.mem (Set.image f s) y) (Set.mem (Set.image f t) y)
      (Exists.intro α (fun z => And (Set.mem s z) (Eq β (f z) y)) x
        (And.intro (Set.mem s x) (Eq β (f x) y)
          (And.left (Set.mem s x) (Set.mem t x)
            (And.left (Set.mem (Set.inter s t) x) (Eq β (f x) y) hx))
          (And.right (Set.mem (Set.inter s t) x) (Eq β (f x) y) hx)))
      (Exists.intro α (fun z => And (Set.mem t z) (Eq β (f z) y)) x
        (And.intro (Set.mem t x) (Eq β (f x) y)
          (And.right (Set.mem s x) (Set.mem t x)
            (And.left (Set.mem (Set.inter s t) x) (Eq β (f x) y) hx))
          (And.right (Set.mem (Set.inter s t) x) (Eq β (f x) y) hx))))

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

theorem Set.diff_subset_left {α : Type} (s t : Set α) :
    Set.subset (Set.diff s t) s :=
  Set.inter_subset_left s (Set.compl t)

theorem Set.diff_subset_compl {α : Type} (s t : Set α) :
    Set.subset (Set.diff s t) (Set.compl t) :=
  Set.inter_subset_right s (Set.compl t)

theorem Set.disjoint_comm {α : Type} (s t : Set α) :
    Set.Disjoint s t → Set.Disjoint t s :=
  fun h x hx => h x (And.intro (Set.mem s x) (Set.mem t x)
    (And.right (Set.mem t x) (Set.mem s x) hx)
    (And.left (Set.mem t x) (Set.mem s x) hx))

theorem Set.disjoint_diff_right {α : Type} (s t : Set α) :
    Set.Disjoint (Set.diff s t) t :=
  fun x h => And.right (Set.mem s x) (Not (Set.mem t x))
    (And.left (Set.mem (Set.diff s t) x) (Set.mem t x) h)
    (And.right (Set.mem (Set.diff s t) x) (Set.mem t x) h)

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

theorem Set.inter_assoc {α : Type} (s t u : Set α) :
    Set.ExtensionalEq (Set.inter (Set.inter s t) u) (Set.inter s (Set.inter t u)) :=
  fun x => Iff.intro
    (Set.mem (Set.inter (Set.inter s t) u) x)
    (Set.mem (Set.inter s (Set.inter t u)) x)
    (fun h => And.intro (Set.mem s x) (And (Set.mem t x) (Set.mem u x))
      (And.left (Set.mem s x) (Set.mem t x)
        (And.left (Set.mem (Set.inter s t) x) (Set.mem u x) h))
      (And.intro (Set.mem t x) (Set.mem u x)
        (And.right (Set.mem s x) (Set.mem t x)
          (And.left (Set.mem (Set.inter s t) x) (Set.mem u x) h))
        (And.right (Set.mem (Set.inter s t) x) (Set.mem u x) h)))
    (fun h => And.intro (Set.mem (Set.inter s t) x) (Set.mem u x)
      (And.intro (Set.mem s x) (Set.mem t x)
        (And.left (Set.mem s x) (Set.mem (Set.inter t u) x) h)
        (And.left (Set.mem t x) (Set.mem u x)
          (And.right (Set.mem s x) (Set.mem (Set.inter t u) x) h)))
      (And.right (Set.mem t x) (Set.mem u x)
        (And.right (Set.mem s x) (Set.mem (Set.inter t u) x) h)))

theorem Set.union_assoc {α : Type} (s t u : Set α) :
    Set.ExtensionalEq (Set.union (Set.union s t) u) (Set.union s (Set.union t u)) :=
  fun x => Iff.intro
    (Set.mem (Set.union (Set.union s t) u) x)
    (Set.mem (Set.union s (Set.union t u)) x)
    (fun h => Or.elim (Set.mem (Set.union s t) x) (Set.mem u x)
      (Set.mem (Set.union s (Set.union t u)) x) h
      (fun hst => Or.elim (Set.mem s x) (Set.mem t x)
        (Set.mem (Set.union s (Set.union t u)) x) hst
        (fun hs => Or.inl (Set.mem s x) (Set.mem (Set.union t u) x) hs)
        (fun ht => Or.inr (Set.mem s x) (Set.mem (Set.union t u) x)
          (Or.inl (Set.mem t x) (Set.mem u x) ht)))
      (fun hu => Or.inr (Set.mem s x) (Set.mem (Set.union t u) x)
        (Or.inr (Set.mem t x) (Set.mem u x) hu)))
    (fun h => Or.elim (Set.mem s x) (Set.mem (Set.union t u) x)
      (Set.mem (Set.union (Set.union s t) u) x) h
      (fun hs => Or.inl (Set.mem (Set.union s t) x) (Set.mem u x)
        (Or.inl (Set.mem s x) (Set.mem t x) hs))
      (fun htu => Or.elim (Set.mem t x) (Set.mem u x)
        (Set.mem (Set.union (Set.union s t) u) x) htu
        (fun ht => Or.inl (Set.mem (Set.union s t) x) (Set.mem u x)
          (Or.inr (Set.mem s x) (Set.mem t x) ht))
        (fun hu => Or.inr (Set.mem (Set.union s t) x) (Set.mem u x) hu)))

theorem Set.inter_idem {α : Type} (s : Set α) :
    Set.ExtensionalEq (Set.inter s s) s :=
  fun x => Iff.intro (Set.mem (Set.inter s s) x) (Set.mem s x)
    (fun h => And.left (Set.mem s x) (Set.mem s x) h)
    (fun h => And.intro (Set.mem s x) (Set.mem s x) h h)

theorem Set.union_idem {α : Type} (s : Set α) :
    Set.ExtensionalEq (Set.union s s) s :=
  fun x => Iff.intro (Set.mem (Set.union s s) x) (Set.mem s x)
    (fun h => Or.elim (Set.mem s x) (Set.mem s x) (Set.mem s x) h (fun hs => hs) (fun hs => hs))
    (fun h => Or.inl (Set.mem s x) (Set.mem s x) h)
