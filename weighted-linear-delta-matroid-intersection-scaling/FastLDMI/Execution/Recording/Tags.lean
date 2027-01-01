import FastLDMI.Execution.Recording.Data
import FastLDMI.Execution.Boundary.Script
import FastLDMI.Execution.Steps.Events

/-! # Distinct tags for elementary instructions -/

open LDMI
namespace FastLDMI.Recording
noncomputable section

set_option synthInstance.maxSize 3500
set_option maxRecDepth 5100
set_option maxHeartbeats 520000
set_option linter.unusedSectionVars false

universe u v
variable {K V W T I : Type} {A : Type u} {B : Type v} {n m i : ℕ}

instance : Layout K LDMI.Event :=
  retype K LDMI.Event.ctorIdx (by
    let tags : List LDMI.Event :=
      [.fzero,.fone,.add,.sub,.mul,.isZero,.inverse,
       .wzero,.plus,.minus,.half,.le,.bit,.izero,
       .next,.prev,.ilt,.ieq,.imod2,.first,.val,
       .eqIdx,.read,.write,.alias,.tag,.project,.move,
       .branch,.scaleIndex,.addIndex,.start,.test,.advance ]
    have h : Function.LeftInverse (fun j : ℕ => (tags[j]?).getD .fzero) LDMI.Event.ctorIdx := by
      intro a; cases a <;> rfl
    exact h.injective)

instance : Layout K Steps.Event :=
  retype K Steps.Event.ctorIdx (by
    let tags : List Steps.Event :=
      [.load,.store,.literal,.tag,.compare,.arithmetic,.field,
       .zero,.index,.jump,.branch,.allocate,.fetch,.divide ]
    have h : Function.LeftInverse (fun j : ℕ => (tags[j]?).getD .load) Steps.Event.ctorIdx := by
      intro a; cases a <;> rfl
    exact h.injective)

instance : Layout K Boundary.UnitOp :=
  retype K Boundary.UnitOp.ctorIdx (by
    let tags : List Boundary.UnitOp :=
      [.load,.store,.project,.tag,.seal,.literal,.branch,
       .setup,.index,.test,.advance,.fetch,.write,.add,
       .sub,.negate,.half ]
    have h : Function.LeftInverse (fun j : ℕ => (tags[j]?).getD .load) Boundary.UnitOp.ctorIdx := by
      intro a; cases a <;> rfl
    exact h.injective)

instance : Layout K Boundary.Choice :=
  retype K Boundary.Choice.ctorIdx (by
    let tags : List Boundary.Choice :=
      [.maximum,.release,.single,.depthZero ]
    have h : Function.LeftInverse (fun j : ℕ => (tags[j]?).getD .maximum) Boundary.Choice.ctorIdx := by
      intro a; cases a <;> rfl
    exact h.injective)

end
end FastLDMI.Recording
