import FastLDMI.PressAudit.Core

/-! The body of Delivery.evaluate with concrete column and circuit handles. -/

namespace FastLDMI.PressAudit
open LDMI Steps
open scoped Matrix

noncomputable section
variable {V U W H K A B : Type}

open Global Global.Finder

abbrev Pass (U W K : Type) := Matrix U W K → W → Count (Output U W K)

def site (f : (U → K) → Pulse (Heavy.Signal U K)) (X : Matrix U W K) (j : W) := do
  let x ← Pulse.read Xᵀ j
  let p ← Pulse.ref f
  p x

theorem site_eq (f : (U → K) → Pulse (Heavy.Signal U K)) {X Y : Matrix U W K}
    {j : W} (e : Xᵀ j = Yᵀ j) : site f X j = site f Y j := by
  have q : Pulse.read Xᵀ j = Pulse.read Yᵀ j := by rw [Pulse.read,Pulse.read,e]
  rw [site,site,q]

def Local [Zero K] (p : Pass U W K) (f : (U → K) → Pulse (Heavy.Signal U K)) :=
  ∀ X j, Preserves ⟨X,j⟩ (p X j).value.1 ∧ denotes observe (p X j) = charge (site f X j)

variable [Field K] [DecidableEq K] [DecidableEq V] [DecidableEq H]
    [DecidableEq U] [DecidableEq W]

def visit (D : Press.Layout V U) (k : V) (c : Program V H K)
    (s : List V) (η : V → K) (δ : Bool) : Pass U W K := fun X j => do
  let x ← events (Column.fix X j)
  let p ← charge (Pulse.ref (core D k c s η δ))
  p x

theorem visit_ok (D : Press.Layout V U) (k : V) {c : Program V H K}
    {m : Heavy.Machine V K} (h : Operates c m) (η : V → K) (δ : Bool) :
    Local (W := W) (visit D k c m.special η δ) (Press.core D k m η δ) := by
  intro X j
  refine ⟨core_separate D k c m.special η δ ⟨X,j⟩,?_⟩
  rw [visit,site]
  apply denotes_bind (Column.fix_ok X j)
  intro x
  apply local_ref
  exact core_ok D k h η δ x

end
end FastLDMI.PressAudit
