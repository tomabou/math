import FastLDMI.Audit.Peak.Scatter
import FastLDMI.Blocking.Pipe.Tier.LiteSlice

/-! # The row mask read by the front sensor -/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
open LDMI Micro Arms.Dag Spool Control FastLDMI.Steps
noncomputable section

variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {H : Finset I} {i k : I} {x y : I → K}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
variable [Fintype I]

variable (l : Mini I K) (old : I → K)

def masked (i : I) : Evaluation K :=
  if i ∈ l.right.bits then ⟨0,[.fetch,.branch,.literal]⟩
  else ⟨l.x i,[.fetch,.branch,.fetch]⟩

def clear (s : List I) : Evaluation (I → K) :=
  let r := scatter (masked l) old s
  ⟨r.value,[.load,.load,.load,.load,.jump] ++ r.events ++ [.store,.jump]⟩

omit [DecidableEq K] in
theorem clear_ok (o : Arms.Dag.Order I) (H : Finset I) :
    Copies old H (clear l old (entries o H)) (localClear H l) := by
  constructor
  · intro i
    simp only [clear,scatter_read,entries_mem,localClear,masked,erase]
    split_ifs <;> rfl
  · have t := scatter_bound (masked l) old (entries o H) 3 (by
      intro i _
      unfold masked
      split <;> simp)
    rw [entries_length] at t
    simp only [clear,List.length_append,List.length_cons,List.length_nil]
    change _ ≤ 12 + 5 + H.card * 8
    omega

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
