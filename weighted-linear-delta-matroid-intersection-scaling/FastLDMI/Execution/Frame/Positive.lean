import FastLDMI.Execution.Frame.Grammar
import FastLDMI.ServiceTime

/-! # A positive charge for every element of the operation list -/

namespace FastLDMI.CallTree
open Global Numeric.Machine
noncomputable section
set_option maxHeartbeats 260000
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500

namespace Framed

theorem individual {l : List Piece} (f : Framed l)
    (h : ∀ j ∈ jobs l, 0 < j.ticks) : ∀ e ∈ l, 0 < e.ticks := by
  induction f with
  | empty => simp
  | single e _ p => simpa using p
  | service op q e fee =>
    simp only [jobs,List.filterMap_cons,job,List.filterMap_nil,List.mem_singleton,
      forall_eq,Job.ticks] at h
    simp [Piece.ticks,h,Nat.lt_of_lt_of_le (by decide : 0 < 4) fee]
  | append _ _ a b =>
    simp only [jobs,List.filterMap_append,List.mem_append,or_imp,forall_and] at *
    exact ⟨a h.1,b h.2⟩

theorem length_bound {l : List Piece} (f : Framed l)
    (h : ∀ j ∈ jobs l, 0 < j.ticks) :
    l.length + 3 * (jobs l).length ≤ duration l := by
  have := jobs_lower l h
  have := f.lower
  omega

end Framed

theorem skip_steps (l : List Steps.Event) (i : List Piece) :
    jobs (l.map Piece.step ++ i) = jobs i := by
  induction l with
  | nil => rfl
  | cons e l ih => exact ih

end
end FastLDMI.CallTree

