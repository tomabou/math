import LDMI.Machine

/-! # A structural representation with only individual scalar leaves -/

open LDMI
namespace FastLDMI.Recording
noncomputable section

set_option synthInstance.maxSize 3500
set_option maxRecDepth 5100
set_option maxHeartbeats 520000
set_option linter.unusedSectionVars false

universe u v
variable {K V W T I : Type} {A : Type u} {B : Type v} {n m i : ℕ}

/-- Tags and scalars stay separate. A pair is two subrecords. -/
inductive Datum (K : Type)
  | empty
  | on
  | natural (n : ℕ)
  | integer (z : ℤ)
  | field (x : K)
  | pair (a b : Datum K)

class Layout (K : Type) (A : Type u) where
  write : A → Datum K
  faithful : Function.Injective write

def record (K : Type) {A : Type u} [Layout K A] (x : A) : Datum K :=
  Layout.write x

theorem faithful [Layout K A] {x y : A} (e : record K x = record K y) : x = y :=
  Layout.faithful e

@[simp] theorem record_eq [Layout K A] {x y : A} :
    record K x = record K y ↔ x = y := ⟨faithful,congrArg _⟩

def retype (K : Type) [Layout K B] (f : A → B) (h : Function.Injective f) :
    Layout K A :=
  ⟨fun x => record K (f x), fun _ _ e => h (faithful e)⟩

instance (priority := low) : Layout K K := ⟨.field,fun _ _ e => Datum.field.inj e⟩
instance : Layout K ℕ := ⟨.natural,fun _ _ e => Datum.natural.inj e⟩
instance : Layout K ℤ := ⟨.integer,fun _ _ e => Datum.integer.inj e⟩
instance : Layout K Bool where
  write x := if x then .on else .empty
  faithful := by intro a b; cases a <;> cases b <;> simp

instance : Layout K (Fin n) := retype K Fin.val Fin.val_injective

instance [Layout K A] [Layout K B] : Layout K (A × B) where
  write x := .pair (record K x.1) (record K x.2)
  faithful := by
    intro a b e
    obtain ⟨p,q⟩ := Datum.pair.inj e
    exact Prod.ext (faithful p) (faithful q)

end
end FastLDMI.Recording
