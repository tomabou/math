import FastLDMI.Audit.MarkedTrace.Service

namespace FastLDMI.Audit.MarkedTrace
open LDMI Global Arbor Numeric Numeric.Dynamic Scaling HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {T I K A B : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K]

variable (c : Marked.Controller T I K)

theorem attempt_iff (α : I → ℤ) (z : Packet T I K × ℕ × ℕ)
    (y : Packet T I K × ℕ) (t : ℕ) :
    Marked.attempt c α z y t ↔
      ∃ p j, c.side.locate (ask z.1 z.2).value p j ∧
        y = (respond c α z.1 p).value ∧
        t = (ask z.1 z.2).events.length + 1 + j + 1 + units c (respond c α z.1 p).path := by
  simp only [Marked.attempt,(ask_exact z.1 z.2).1,(ask_exact z.1 z.2).2,
    fun p => (respond_exact c α z.1 p).1,fun p => (respond_exact c α z.1 p).2]

/-- The miss path has no exchange, no matrix operation and no cache
rewrite. Its seven events are option dispatch and pairing. -/
theorem miss (α : I → ℤ) (x : Packet T I K) :
    (respond c α x none).value = (x,0) ∧
      (respond c α x none).path = basic [.tag,.branch,.load,.load,.load,.store,.store] :=
  ⟨rfl,rfl⟩

end
end FastLDMI.Audit.MarkedTrace
