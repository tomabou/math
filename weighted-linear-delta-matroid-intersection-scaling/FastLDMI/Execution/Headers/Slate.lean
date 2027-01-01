import FastLDMI.Execution.Headers.Copy
import FastLDMI.Global.Slate.Plan

/-! # The routing table reads the counter of the copied list. -/

open LDMI
namespace FastLDMI.Global.Slate
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot
open Pulse.Consecutive

noncomputable section
variable {V W K : Type} [DecidableEq V] [DecidableEq W]

def sizedPlan (v : Axis V) (ω : Axis W) (d : Depot.Grid V W)
    (C : Finset V) (h : V) (x : Bed V K) (φ : V → K) (L : ℤ)
    (l : List V) (b : Fin l.length) (sons : List V) (f : V → ℕ) (j : V) :=
  resume l fun a =>
    observe (do
      let n ← ref a.size
      let t ← Depot.log n
      let u ← route v ω (fin a.size) d C h x φ L a.view (b.cast a.agrees.symm) sons j t
      let _ ← ref C
      let _ ← ref h
      let _ ← ref j
      let _ ← ref f
      let _ ← ref n
      ref (Plan.mk a.size C h j f u))

theorem sizedPlan_eq (v : Axis V) (ω : Axis W) (d : Depot.Grid V W)
    (C : Finset V) (h : V) (x : Bed V K) (φ : V → K) (L : ℤ)
    (l : List V) (b : Fin l.length) (sons : List V) (f : V → ℕ) (j : V) :
    sizedPlan v ω d C h x φ L l b sons f j =
      observe (fromList v ω d C h x φ L l b sons f j) := by
  simp only [sizedPlan,fromList,resume_eq,observe,bind_val,bind_time]
  rfl

end
end FastLDMI.Global.Slate

