import FastLDMI.Audit.Calls.Receipt
import FastLDMI.Dale.Arrange

/-! # Building a star order and invoking the coordinate routine -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Audit.Calls
open Polar Arms Scaling
noncomputable section
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 280000


open Global.Finder Gale Coast Shoal Crag Reef Ford Weir Arms.TJ Dale
variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
  [Field K] [DecidableEq K]

theorem dale_prepare (d : Axis V) (C : Context U V K) (p : V) (r : List V) (f : V → K) :
    Linked (Dale.graph d C r f) (long C.star p C.arms)
      (if p ∈ C.star then 12 else 8) pass (Dale.prepare d C p r f) := by
  obtain ⟨P,t,n,a⟩ := Gale.run d (long C.star p C.arms) r C.hub C.form univ f
  refine Linked.before (p:=Dale.graph d C r f) (x:=long C.star p C.arms)
    (Dale.det d C r f) [] ⟨P,n,t,a⟩ ?_ ?_
  · simp only [Dale.prepare,Pulse.bind_val,Dale.initCase]
  simp only [Dale.prepare,Pulse.bind_time,Dale.initCase]
  by_cases y : p ∈ C.star <;>
    simp [Pulse.test_time,Pulse.ref_time,Pulse.cons,Pulse.bit,y] <;> omega

end
end FastLDMI.Audit.Calls
