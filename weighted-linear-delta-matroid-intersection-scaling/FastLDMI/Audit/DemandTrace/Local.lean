import FastLDMI.Audit.Calls.Platter

namespace FastLDMI.Audit.DemandTrace
open Matrix Finset LDMI Sum
open Global Global.Finder Polar Bundle Arms Arbor Scaling Small Platter
noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2300
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    {P : Input V K} {X : Store V K} {L : Matrix V V K}
    {Y₀ : Badge.Info V K} {z : V → Spoke.Cell V K}
    {M γ c t f g w : ℕ} {ε : ℝ}
    {d : Platter.Plan ε V K} {i : V} {l : List V}

/-- Operands of issue in a nonempty component. The index array and
the vertex vector are both the results of the preceding loops. -/
def Issued (a : Platter.Concrete.Settings V K) (mate : V → V) (X : Store V K) (i : V)
    (l : List V) (j : Fin l.length) : Prop :=
  let e := (Pulse.vector l).val
  let idx := (Slate.index a.axis (Redo.slots l.length) e j).val
  Calls.Linked (a.desk.process l.length) (mate,i,idx i,X.nodes i,e) 30 Calls.pass
    (Platter.Concrete.issue a mate X e idx i)

theorem issue_paid (s : Platter.Scene d M γ f t c g w P X L Y₀ z)
    (h : i ∈ sons univ X.m) (p : P.mate i ≠ i) (k : i ∉ d.high g X.m)
    (m : l.Nodup) (q : l.toFinset = part univ X.m i) (j : Fin l.length) :
    Issued (Platter.Concrete.erase d) P.mate X i l j := by
  have e := Slate.span m q
  rw [members] at e
  have b := (Slate.index_ok d.axis (Redo.slots l.length) e.inj j).1
  have top : l.get ((Slate.index d.axis (Redo.slots l.length) l.get j).val i) = i := by
    obtain ⟨u,r⟩ := e.fill i ⟨trivial,(mem_sons.mp h).2⟩
    rw [← r,b u]
  have narrow : Platter.narrow d.ties d.N g l.length := by
    rw [← List.toFinset_card_of_nodup m,q]
    exact not_not.mp fun z => k (mem_filter.mpr ⟨h,z⟩)
  unfold Issued
  rw [Pulse.vector_val]
  exact Calls.issue_concrete ⟨e,b,top,narrow⟩ s p

end
end FastLDMI.Audit.DemandTrace
