import FastLDMI.Audit.DemandTrace.LedgerSolve

namespace FastLDMI.Audit.DemandTrace
open LDMI Global Arbor Global.Finder HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {T I K A B : Type} {n : ℕ} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K]

variable (c : Device T I K n)
    (X : Store (Axes T I) K) (A : Square T I K)
    (z : Axes T I → Spoke.Cell (Axes T I) K) (live : Finset T) (g lim : ℕ)

/-- The last action of an actual query has a finite execution. The
same witness supplies the result sent to the scalar report and all
the cost between dispatch and return. -/
def Paid (v : View T I K) (live : Finset T) (g : ℕ) :=
  ∃ y t, request c v.2.1 v.1 (args v live g) y t

def Found (r : Marked.Answer T I) (t : ℕ) : Prop :=
  let v := viewAt c X A z g
  ∃ y k, request c v.val.2.1 v.val.1 (args v.val live g) y k ∧
    r = (Platter.report y).val ∧
    t = 81 + (Pulse.tab c.settings.axis Platter.opposite).time + v.time + (1+k)

theorem solve_iff (h : Paid c (viewAt c X A z g).val live g)
    (r : Marked.Answer T I) (t : ℕ) :
    ((solve c (X,A,z,live,g,lim)).value = r ∧
      units c (solve c (X,A,z,live,g,lim)).path = t) ↔
    Found c X A z live g r t := by
  obtain ⟨a,b⟩ := solve_result c X A z live g lim
  constructor
  · rintro ⟨rfl,rfl⟩
    obtain ⟨y,k,e⟩ := h
    obtain ⟨u,w⟩ := selected c e
    exact ⟨y,k,e,by rw [a,u],by rw [b,w]⟩
  · rintro ⟨y,k,e,rfl,rfl⟩
    obtain ⟨u,w⟩ := selected c e
    exact ⟨by rw [a,u],by rw [b,w]⟩

end
end FastLDMI.Audit.DemandTrace
