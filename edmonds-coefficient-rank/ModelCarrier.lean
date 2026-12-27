import ModelGauge

/-!
# Data representation for a scalar implementation

The program uses concrete data throughout. A `Carrier F X` specifies how to
replace abstract scalars F by concrete values R inside X, including nested
arrays. The relations are specifications only. They are absent from the
interpreter and cannot be consulted by a program.
-/

set_option autoImplicit false
namespace BoundedRank

def optRel {A B : Type} (r : A → B → Prop) : Option A → Option B → Prop
  | none, none => True
  | some a, some b => r a b
  | _, _ => False

def Layout.rel : {ι : Type} → Layout ι → ι → ι → Prop
  | _, .fin _, i, j => i = j
  | _, .prod l r, i, j => l.rel i.1 j.1 ∧ r.rel i.2 j.2
  | _, .opt l, i, j => optRel l.rel i j

theorem Layout.rel_iff {ι : Type} (l : Layout ι) (i j : ι) : l.rel i j ↔ i = j := by
  induction l with
  | fin => rfl
  | prod l r hl hr => simp [rel, hl, hr, Prod.ext_iff]
  | opt l hl => cases i <;> cases j <;> simp [rel, optRel, hl]

/-- A change of scalar representation and its specification. -/
class Carrier (F X : Type) where
  store : Type → Type
  gauge : {R : Type} → Gauge R → Gauge (store R)
  relate : {R : Type} → (F → R → Prop) → X → store R → Prop

namespace Carrier

variable {F R X Y ι : Type}

abbrev Box (F X R : Type) [Carrier F X] := store (F := F) (X := X) R
abbrev measure (F X : Type) [Carrier F X] (g : Gauge R) := gauge (F := F) (X := X) g
abbrev rel [Carrier F X] (r : F → R → Prop) := relate (X := X) r

instance scalar (F : Type) : Carrier F F := ⟨fun R => R, fun g => g, fun r => r⟩
instance (F : Type) : Carrier F Unit := ⟨fun _ => Unit, fun _ => .blank, fun _ => Eq⟩
instance (F : Type) : Carrier F Bool := ⟨fun _ => Bool, fun _ => .blank, fun _ => Eq⟩
instance (F : Type) : Carrier F ℕ := ⟨fun _ => ℕ, fun _ => .nat, fun _ => Eq⟩
instance (priority := low) (F ι : Type) [Index ι] : Carrier F ι :=
  ⟨fun _ => ι, fun _ => Index.gauge ι, fun _ => Layout.rel Index.layout⟩
instance [Carrier F X] [Carrier F Y] : Carrier F (X × Y) where
  store R := Box F X R × Box F Y R
  gauge g := .prod (measure F X g) (measure F Y g)
  relate r x y := rel r x.1 y.1 ∧ rel r x.2 y.2
instance [Carrier F X] : Carrier F (Option X) where
  store R := Option (Box F X R)
  gauge g := .opt (measure F X g)
  relate r := optRel (rel r)
instance [Carrier F X] : Carrier F (ι → X) where
  store R := ι → Box F X R
  gauge g := .tab (measure F X g)
  relate r x y := ∀ i, rel r (x i) (y i)

theorem index_iff [Index ι] (r : F → R → Prop) (i j : ι) : rel r i j ↔ i = j :=
  Layout.rel_iff Index.layout i j

end Carrier
end BoundedRank
