import FastLDMI.Gate.Plate
import FastLDMI.Audit.DemandTrace.LedgerSolve
import FastLDMI.Audit.DemandTrace.Observe

/-! # Every routine actually issued by a ready search has a finite derivation

These results read the operands from the recorded execution. Filtering out
scalar events preserves each routine. Preparation cannot reach one, even on
a failed lookup. Search has just one such call, on the computed root view.
-/
namespace FastLDMI.Gate.Paid
open Global Global.Finder Audit Audit.DemandTrace
noncomputable section

set_option synthInstance.maxSize 2300
set_option maxRecDepth 3700
set_option maxHeartbeats 300000
set_option linter.unusedSectionVars false

variable {T I K : Type} {n : ℕ} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K]
variable {s : Slots (Axes T I)} {H : Finset (Axes T I)} {arg : Arg T I K}

theorem in_calls {p : Path T I K} (e : .routine s H arg ∈ p) :
    .routine s H arg ∈ calls p :=
  List.mem_filter.mpr ⟨e,rfl⟩

theorem prepare (c : Device T I K n) (x : Cache.Rig.Request T I K) :
    .routine s H arg ∉ (DemandTrace.prepare c x).path := by
  rcases x with ⟨X,C,rest⟩
  intro e
  have h := in_calls e
  rw [prepare_calls] at h
  split at h <;> simp only [List.mem_singleton, List.not_mem_nil, reduceCtorEq] at h

theorem solve (c : Device T I K n) (x : Cache.Rig.Exposed T I K)
    (a : Gate.ready c.settings c.terms c.pairs c.catalog c.width x)
    (e : .routine s H arg ∈ (DemandTrace.solve c x).path) :
    ∃ y k, request c s H arg y k := by
  rcases x with ⟨X,A,z,live,g,lim⟩
  have h := in_calls e
  rw [solve_calls] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h
  · cases h
  · cases h
    exact a

end
end FastLDMI.Gate.Paid
