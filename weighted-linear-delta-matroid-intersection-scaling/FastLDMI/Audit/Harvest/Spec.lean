import FastLDMI.Audit.Harvest.Run

namespace FastLDMI.Audit.HarvestTrace
open LDMI Sum Harvest Arbor Unroll Redo Numeric Numeric.Entry Scaling
noncomputable section

variable {T I K : Type} [DecidableEq T] [DecidableEq I] [Field K] [DecidableEq K]
    (v : Axis (Axes T I)) (r : Axis I) (m : ℕ)

/-- Neither a chart nor a certificate nor a budget is an argument to this evaluation. -/
def execute (X : Store (Axes T I) K) : Steps.Evaluation (Harvest.Code.Output m I K) :=
  (run v r m X).act

theorem run_exact (X : Store (Axes T I) K) :
    (execute v r m X).Emits (Harvest.Code.run v r m X).val (Harvest.Code.run v r m X).time :=
  (run v r m X).ok

theorem task_iff (X : Store (Axes T I) K) (A : Canopy (Fin m) I K) (t : ℕ) :
    Harvest.Code.task v r m X A t ↔ (execute v r m X).Emits (some A) t := by
  obtain ⟨e,c⟩ := run_exact v r m X
  rw [Harvest.Code.task,Steps.Evaluation.Emits,e,c]
  exact and_congr Iff.rfl eq_comm

variable [Fintype T] [Fintype I] {F : Numeric.Face T I K} {X : Store (Axes T I) K}
    {L : Matrix (Axes T I) (Axes T I) K} {n h : ℕ}

theorem spec (size : Harvest.Code.Space v r m n h) (p : Alt F.chart.mat)
    (f : Forest (plant F.chart) All X L) :
    ∃ A, (execute v r m X).value = some A ∧ A.Represents F ∧
      (execute v r m X).events.length ≤ 2400*(n+1)^2*(h+1) := by
  obtain ⟨⟨A,b,a⟩,l⟩ := Harvest.Code.spec v r m size p f
  obtain ⟨e,c⟩ := run_exact v r m X
  exact ⟨A,e.trans b,a,c.trans_le l⟩

end
end FastLDMI.Audit.HarvestTrace
