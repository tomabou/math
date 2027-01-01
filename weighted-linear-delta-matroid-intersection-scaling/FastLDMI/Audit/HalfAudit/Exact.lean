import FastLDMI.MM.Core

/-!
# Contract for one exact halving operation

The audit uses a total extension to allow discussion of execution
independence. No condition, even on time, is imposed for an odd input
or for a negative input. Only the nonnegative even case is authorized.
-/
namespace FastLDMI.HalfAudit
open MM (Result)

def Exact (h : Int → Result Int) := ∀ k : Int, 0 ≤ k → h (2*k) = ⟨k,1⟩

theorem Exact.even {h : Int → Result Int} (e : Exact h) {u : Int}
    (p : 0 ≤ u) (k : u = 2*(u/2)) : h u = ⟨u/2,1⟩ :=
  (congrArg h k).trans (e _ (by omega))

/-- Witness of consistency. The replacement theorems quantify over every
implementation of the contract and do not appeal to this witness. -/
theorem exact_example : Exact (fun x => ⟨x/2,1⟩) := by
  intro k _
  change (⟨2*k/2,1⟩ : Result Int) = ⟨k,1⟩
  rw [show 2*k/2 = k by omega]

end FastLDMI.HalfAudit
