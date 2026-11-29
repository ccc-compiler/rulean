-- Core library foundations: products, dependent pairs, subtypes, functions,
-- equivalences, and Boolean operations.
--
-- Everything here is ordinary `structure` / `def` / `theorem`, so the
-- kernel checks it like any other development.

structure Prod (α β : Type) where {
  fst : α,
  snd : β
}

def Prod.swap {α β : Type} (p : Prod α β) : Prod β α :=
  Prod.mk β α p.snd p.fst

def Prod.map {α β γ δ : Type} (f : α → β) (g : γ → δ) (p : Prod α γ) : Prod β δ :=
  Prod.mk β δ (f p.fst) (g p.snd)

theorem Prod.swap_swap {α β : Type} (p : Prod α β) :
    Eq (Prod α β) (Prod.swap (Prod.swap p)) p :=
  Prod.eta α β p

theorem Prod.fst_swap {α β : Type} (p : Prod α β) :
    Eq β (Prod.fst β α (Prod.swap p)) p.snd := rfl

theorem Prod.snd_swap {α β : Type} (p : Prod α β) :
    Eq α (Prod.snd β α (Prod.swap p)) p.fst := rfl

structure Sigma (α : Type) (β : α → Type) where {
  fst : α,
  snd : β fst
}

def Sigma.map {α : Type} {β γ : α → Type}
    (f : (a : α) → β a → γ a) (s : Sigma α β) : Sigma α γ :=
  Sigma.mk α γ s.fst (f s.fst s.snd)

structure Subtype (α : Type) (p : α → Prop) where {
  val : α,
  property : p val
}

def Subtype.map {α β : Type} (f : α → β) (p : α → Prop) (q : β → Prop)
    (h : (a : α) → p a → q (f a)) (s : Subtype α p) : Subtype β q :=
  Subtype.mk β q (f s.val) (h s.val s.property)

def Function.id {α : Type} (a : α) : α := a

def Function.comp {α β γ : Type} (g : β → γ) (f : α → β) (a : α) : γ := g (f a)

theorem Function.comp_assoc_apply {α β γ δ : Type}
    (h : γ → δ) (g : β → γ) (f : α → β) (a : α) :
    Eq δ (Function.comp h (Function.comp g f) a)
      (Function.comp (Function.comp h g) f a) := rfl

theorem Function.id_comp_apply {α β : Type} (f : α → β) (a : α) :
    Eq β (Function.comp (Function.id) f a) (f a) := rfl

theorem Function.comp_id_apply {α β : Type} (f : α → β) (a : α) :
    Eq β (Function.comp f (Function.id) a) (f a) := rfl

def Function.Injective {α β : Type} (f : α → β) : Prop :=
  (a b : α) → Eq β (f a) (f b) → Eq α a b

def Function.Surjective {α β : Type} (f : α → β) : Prop :=
  (b : β) → Exists α (fun a => Eq β (f a) b)

theorem Function.comp_injective {α β γ : Type} (g : β → γ) (f : α → β)
    (hg : Function.Injective g) (hf : Function.Injective f) :
    Function.Injective (Function.comp g f) :=
  fun a b h => hf a b (hg (f a) (f b) h)

structure Equiv (α β : Type) where {
  toFun : α → β,
  invFun : β → α,
  left_inv : (a : α) → Eq α (invFun (toFun a)) a,
  right_inv : (b : β) → Eq β (toFun (invFun b)) b
}

def Equiv.refl (α : Type) : Equiv α α :=
  Equiv.mk α α (fun a => a) (fun a => a) (fun a => rfl) (fun a => rfl)

def Equiv.symm {α β : Type} (e : Equiv α β) : Equiv β α :=
  Equiv.mk β α e.invFun e.toFun e.right_inv e.left_inv

def Equiv.trans {α β γ : Type} (e₁ : Equiv α β) (e₂ : Equiv β γ) : Equiv α γ :=
  Equiv.mk α γ
    (fun a => e₂.toFun (e₁.toFun a))
    (fun c => e₁.invFun (e₂.invFun c))
    (fun a => by rw [e₂.left_inv (e₁.toFun a)]; rw [e₁.left_inv a])
    (fun c => by rw [e₁.right_inv (e₂.invFun c)]; rw [e₂.right_inv c])

def Bool.not (b : Bool) : Bool := if b then Bool.false else Bool.true

def Bool.and (a b : Bool) : Bool := if a then b else Bool.false

def Bool.or (a b : Bool) : Bool := if a then Bool.true else b

theorem Bool.not_true : Eq Bool (Bool.not Bool.true) Bool.false := rfl

theorem Bool.not_false : Eq Bool (Bool.not Bool.false) Bool.true := rfl

theorem Bool.and_true (b : Bool) : Eq Bool (Bool.and Bool.true b) b := rfl

theorem Bool.or_false (b : Bool) : Eq Bool (Bool.or Bool.false b) b := rfl

#eval Bool.and Bool.true Bool.false
#eval Bool.or Bool.false Bool.true
#eval Bool.not Bool.true

inductive Decidable (p : Prop) where {
  isTrue : p → Decidable p,
  isFalse : Not p → Decidable p
}

def Decidable.ofTrue (p : Prop) (h : p) : Decidable p :=
  Decidable.isTrue p h

def Decidable.ofFalse (p : Prop) (h : Not p) : Decidable p :=
  Decidable.isFalse p h

def Decidable.not (p : Prop) (d : Decidable p) : Decidable (Not p) :=
  match d with
  | Decidable.isTrue h => Decidable.isFalse (Not p) (fun hn => hn h)
  | Decidable.isFalse hn => Decidable.isTrue (Not p) hn

structure DecidableEq (α : Type) where {
  decEq : (a b : α) → Decidable (Eq α a b)
}
