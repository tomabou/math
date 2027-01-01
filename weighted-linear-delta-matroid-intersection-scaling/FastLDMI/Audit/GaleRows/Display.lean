import FastLDMI.Audit.GaleRows.Patch
import FastLDMI.Execution.Steps.Gale

/-! Recover both the original display and the version with a first-contact event trace. -/

namespace FastLDMI.Audit.GaleRows
open LDMI MM Steps
noncomputable section

variable {V K : Type} [DecidableEq V] [Field K]

open Arms.Dag
variable [Fintype V] [DecidableEq K]
  (d : Axis V) (l r : List V) (s : Finset V) (D : Scan.Data V K) (x : Page V K)

def display : Measured (Gale.Sheet V K) :=
  let t := patch d r s D x
  let v := Gale.extract d l r s (expose t.result)
  ⟨v.result,t.time + v.time +
    steps [.read,.read,.read,.read,.jump,.read,.read,.read,.jump,.read,.write]⟩

theorem display_eq : display d l r s D x = Gale.display d l r s D := by
  simp only [display,Gale.display,patch_value,patch_time]

def traced : Measured (Gale.Sheet V K) :=
  let t := patch d r s D x
  let v := Gale.extractTraced d l r s (expose t.result)
  ⟨v.result,t.time + v.time +
    steps [.read,.read,.read,.read,.jump,.read,.read,.read,.jump,.read,.write]⟩

theorem traced_eq {H : Finset V} (w : Gale.SetUp D.hub D.B s D.c H l r) :
    traced d l r s D x = Gale.display d l r s D := by
  rw [← Gale.displayTraced_eq d w]
  simp only [traced,Gale.displayTraced,patch_value,patch_time]

theorem traced_time {H : Finset V} (w : Gale.SetUp D.hub D.B s D.c H l r) :
    (traced d l r s D x).time ≤ 54000*(d.len+1)*(r.length+1) := by
  rw [traced_eq d l r s D x w]
  exact (Gale.display_ok d w).2.2

end
end FastLDMI.Audit.GaleRows
