import FastLDMI.Audit.DemandTrace.Local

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

/-- Every non-skipped loop iteration in the actual root view
has a nonempty collected child and a linked desk call. The quantifier
includes the particular initial index 0 used in the cons branch. -/
def Covered (a : Platter.Concrete.Settings V K) (mate : V → V) (X : Store V K)
    (g : ℕ) : Prop :=
  let C := (Pulse.mask a.axis (fun _ => Pulse.ref true)).val
  let l := (Slate.children a.axis C X.m).val
  let H := (Platter.Concrete.labels a g X.m).val
  ∀ i ∈ l, let b := (Pulse.bit H i).val
           let j := (Pulse.read mate i).val
           let e := (Pulse.equal a.axis j i).val
           ¬ (Pulse.either b e).val →
             let w := (Platter.collect a.axis X.m i).val
             w ≠ [] ∧ ∀ k : Fin w.length, Issued a mate X i w k

theorem covered (s : Platter.Scene d M γ f t c g w P X L Y₀ z) :
    Covered (Platter.Concrete.erase d) P.mate X g := by
  have a : (Pulse.mask d.axis (fun _ => Pulse.ref true)).val = univ := by
    ext
    simp [Pulse.mask_val]
  have b : (Platter.Concrete.labels (Platter.Concrete.erase d) g X.m).val = d.high g X.m :=
    (Platter.labels_ok d g X.m).1
  unfold Covered
  rw [show (Pulse.mask (Platter.Concrete.erase d).axis
      (fun _ => Pulse.ref true)).val = univ from a,b]
  dsimp only
  intro i mem k
  have hi : i ∈ sons univ X.m := by
    rw [← (Slate.children_ok d.axis univ X.m).1.2]
    exact List.mem_toFinset.mpr mem
  simp only [Pulse.either_val,Pulse.bit,Pulse.equal,Pulse.read,decide_eq_true_eq] at k
  obtain ⟨m,p⟩ := not_or.mp k
  obtain ⟨u,v⟩ := (Platter.collect_ok d.axis X.m i).1
  refine ⟨?_,issue_paid s hi p m u v⟩
  intro r
  have t := childAt hi
  change (Platter.collect d.axis X.m i).val = [] at r
  rw [← v,r,List.toFinset_nil] at t
  exact notMem_empty _ t

end
end FastLDMI.Audit.DemandTrace
