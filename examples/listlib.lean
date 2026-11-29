-- The List library, written with structural recursion.
--
-- A `def` may call itself: every recursive call must be on a structurally
-- smaller argument, and it is compiled to the recursor of the inductive
-- type, so the definition both typechecks and computes.
--
-- The recursive call has to use the function's own arguments; a call that
-- changes another argument (an accumulator, say) is rejected, because the
-- induction hypothesis would not stand for it.

def len {α : Type} (l : List α) : Nat :=
  match l with
  | nil => 0
  | cons a t => Nat.succ (len t)

def append {α : Type} (l₁ l₂ : List α) : List α :=
  match l₁ with
  | nil => l₂
  | cons a t => List.cons α a (append t l₂)

def map {α β : Type} (f : α → β) (l : List α) : List β :=
  match l with
  | nil => List.nil β
  | cons a t => List.cons β (f a) (map f t)

def rev {α : Type} (l : List α) : List α :=
  match l with
  | nil => List.nil α
  | cons a t => append (rev t) (List.cons α a (List.nil α))

def sum (l : List Nat) : Nat :=
  match l with
  | nil => 0
  | cons a t => Nat.add a (sum t)

-- The definitions compute.
#eval len (List.cons Nat 1 (List.cons Nat 2 (List.cons Nat 3 (List.nil Nat))))
#eval sum (List.cons Nat 1 (List.cons Nat 2 (List.nil Nat)))
#eval map (fun n => Nat.mul n 2) (List.cons Nat 3 (List.cons Nat 4 (List.nil Nat)))
#eval append (List.cons Nat 1 (List.nil Nat)) (List.cons Nat 2 (List.nil Nat))
#eval rev (List.cons Nat 1 (List.cons Nat 2 (List.nil Nat)))

-- And they can be reasoned about: the length of an append is the sum of the
-- lengths.
theorem len_append {α : Type} (l₁ l₂ : List α) :
    Eq Nat (len (append l₁ l₂)) (Nat.add (len l₁) (len l₂)) := by
  induction l₁ with
  | nil =>
    rw [Nat.zero_add];
    rfl
  | cons a t ih =>
    rw [ih];
    rw [Nat.succ_add];
    rfl

theorem len_map {α β : Type} (f : α → β) (l : List α) :
    Eq Nat (len (map f l)) (len l) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [ih];
    rfl

theorem append_nil {α : Type} (l : List α) :
    Eq (List α) (append l (List.nil α)) l := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [ih]; rfl

theorem append_assoc {α : Type} (l₁ l₂ l₃ : List α) :
    Eq (List α) (append (append l₁ l₂) l₃) (append l₁ (append l₂ l₃)) := by
  induction l₁ with
  | nil => rfl
  | cons a t ih => rw [ih]; rfl

theorem map_append {α β : Type} (f : α → β) (l₁ l₂ : List α) :
    Eq (List β) (map f (append l₁ l₂))
      (append (map f l₁) (map f l₂)) := by
  induction l₁ with
  | nil => rfl
  | cons a t ih => rw [ih]; rfl

theorem map_id {α : Type} (l : List α) :
    Eq (List α) (map (fun (x : α) => x) l) l := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [ih]; rfl

theorem map_map {α β γ : Type} (g : β → γ) (f : α → β) (l : List α) :
    Eq (List γ) (map g (map f l)) (map (fun x => g (f x)) l) := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [ih]; rfl

theorem len_rev {α : Type} (l : List α) :
    Eq Nat (len (rev l)) (len l) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [len_append (rev t) (List.cons α a (List.nil α))];
    rw [ih];
    rw [Nat.add_one (len t)];
    rfl

theorem rev_append {α : Type} (l₁ l₂ : List α) :
    Eq (List α) (rev (append l₁ l₂))
      (append (rev l₂) (rev l₁)) := by
  induction l₁ with
  | nil => rw [append_nil (rev l₂)]; rfl
  | cons a t ih =>
    rw [ih];
    rw [append_assoc (rev l₂) (rev t) (List.cons α a (List.nil α))];
    rfl

theorem rev_rev {α : Type} (l : List α) :
    Eq (List α) (rev (rev l)) l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [rev_append (rev t) (List.cons α a (List.nil α))];
    rw [ih];
    rfl

theorem sum_append (l₁ l₂ : List Nat) :
    Eq Nat (sum (append l₁ l₂)) (Nat.add (sum l₁) (sum l₂)) := by
  induction l₁ with
  | nil => rw [Nat.zero_add]; rfl
  | cons a t ih =>
    rw [ih];
    rw [← Nat.add_assoc];
    rfl
