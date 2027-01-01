import FastLDMI.Execution.Steps.Search
import FastLDMI.Gale.Inspect

/-! The use of the traced search by the top-class extraction routine.
The caller consumes the two handles returned by the search and adds the
length of its log exactly once. -/

open LDMI
namespace FastLDMI.Gale
open Arms Polar Port Dag Arms.Coordinates Scalar Scan Arms.ScanView
open Steps.ActiveRow
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {D : Scan.Data V K} {B : Matrix V V K} {s H : Finset V} {l r : List V} {f : V → K}

def extractTraced (d : Axis V) (l r : List V) (s : Finset V) (D : Scan.Data V K) :
    Measured (Sheet V K) :=
  let v := search d D l r
  let w := sheet d s v.value.1 v.value.2
  ⟨w.result,v.events.length + w.time + steps [.read,.read,.read,.read,.jump,.read,.read,.read,
    .read,.jump,.read,.write]⟩

theorem extractTraced_eq (d : Axis V) (w : SetUp D.hub B s f H l r)
    (a : Pad D.hub B s f D.B D.c) (e : Spoke.Fan D H) :
    extractTraced d l r s D = extract d l r s D := by
  have g : Proper D := ⟨a.base.fix,a.alt⟩
  obtain ⟨h,k⟩ := search_exact d e w.lists g.facts
  simp only [extractTraced,extract,h,k]

def displayTraced (d : Axis V) (l r : List V) (s : Finset V) (D : Scan.Data V K) :
    Measured (Sheet V K) :=
  let t := patch d r s D
  let v := extractTraced d l r s t.result
  ⟨v.result,t.time + v.time +
    steps [.read,.read,.read,.read,.jump,.read,.read,.read,.jump,.read,.write]⟩

theorem displayTraced_eq (d : Axis V) (w : SetUp D.hub D.B s D.c H l r) :
    displayTraced d l r s D = display d l r s D := by
  obtain ⟨a,e,_⟩ := patched d w
  have h := extractTraced_eq (D := (patch d r s D).result) d w a e
  simp only [displayTraced,display,h]

theorem displayTraced_ok (d : Axis V) (w : SetUp D.hub D.B s D.c H l r) :
    let z := displayTraced d l r s D
    Holds D.hub D.B s D.c z.result ∧ z.result.count ≤ r.length+1 ∧
      z.time ≤ 54000*(d.len+1)*(r.length+1) := by
  rw [displayTraced_eq d w]
  exact display_ok d w

end
end FastLDMI.Gale
