import NR15.Tier.WireRun
import NR15.Chart.Sheet

/-! Lift a solved set of wire equations to the whole graph,
including covectors on the original coordinates. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Wire
open NR53 NR53.Phys NR53.Skew NR53.Wedge Classical Matrix Finset
variable {F I V E : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype E] {h : ℕ}
  {Z : FieldBook F I E V} {S : I → V → F}
  (d : Fin h ≃ E) (s : Simple Z) (q : Solution Z S)
include d s

theorem Simple.correction (x : V → F) :
    ∃ v : V → F, (∀ k : V, k ∉ Set.range (tip Z d) → v k = 0) ∧
      (∀ e, (Z.mat *ᵥ v) (Z.names.extra e true) = 0) ∧
      (∀ e, (Z.mat *ᵥ (x + v)) (Z.names.extra e false) = 0) := by
  have r : Regular (system Z d)ᵀ := by
    rw [regular_iff,isUnit_transpose,← regular_iff]
    exact s.nonsingular d
  obtain ⟨y,a⟩ := r.surj ((Z.mat *ᵥ x) ∘ outer Z d)
  refine ⟨embed (tip Z d) y,fun i z => embed_out (fun j b => z ⟨_,b.symm⟩) _,?_,?_⟩
  · intro e
    change Z.mat _ ⬝ᵥ embed (tip Z d) y = _
    rw [dot_embed]
    apply sum_eq_zero
    exact fun i _ => mul_eq_zero_of_left (s.clear _ _) _
  intro e
  obtain ⟨i,rfl⟩ := d.surjective e
  rw [mulVec_add,Pi.add_apply]
  change ((Z.mat *ᵥ x) ∘ outer Z d) i + Z.mat (outer Z d i) ⬝ᵥ embed (tip Z d) y = _
  have b : Z.mat (outer Z d i) ∘ tip Z d = -((system Z d)ᵀ i) :=
    funext fun j => s.alt.entry _ _
  rw [dot_embed,b,neg_dotProduct,← a]
  exact add_neg_cancel _

include q
theorem Solution.portGraph : NR15.Trace.PortGraph Z.names Z.mat (kernel Z S) := by
  intro x
  obtain ⟨v,a,b,c⟩ := s.correction d (extend S x)
  have k := q.feasible x
  have w (e t) : (Z.mat *ᵥ (extend S x + v)) (Z.names.extra e t) = 0 := by
    cases t
    · exact c e
    rw [mulVec_add,Pi.add_apply,k.2,b,add_zero]
  refine ⟨extend S x + v,?_,?_,w⟩
  · intro i
    rw [Pi.add_apply,a _ (by simp [tip,Names.first,Names.extra]),add_zero]
    exact congrFun (q.ordinary x) i
  intro i
  have t : S i ⬝ᵥ Z.mat *ᵥ v = 0 := by
    rw [s.alt.skew]
    have u : v ⬝ᵥ Z.mat *ᵥ S i = 0 := by
      apply sum_eq_zero
      intro l _
      by_cases z : l ∈ Set.range (tip Z d)
      · obtain ⟨j,rfl⟩ := z
        exact mul_eq_zero_of_right _ ((q.clean _).2 (d j))
      exact mul_eq_zero_of_left (a _ z) _
    rw [u,neg_zero]
  have r : S i ⬝ᵥ Z.mat *ᵥ (extend S x + v) =
      (Z.mat *ᵥ (extend S x + v)) (Z.names.first i) := by
    rw [dotProduct,split_sum Z d]
    simp only [outer,tip,w,mul_zero,sum_const_zero,add_zero]
    change (S i ∘ Z.names.first) ⬝ᵥ ((Z.mat *ᵥ (extend S x + v)) ∘ Z.names.first) = _
    rw [q.basis,axis_dot];rfl
  rw [← r,mulVec_add,dotProduct_add,t,add_zero]
  change S i ⬝ᵥ Z.mat *ᵥ (∑ j, x j • S j) = ∑ j, _ * _
  rw [mulVec_sum,dotProduct_sum]
  exact sum_congr rfl fun j _ => (by rw [mulVec_smul,dotProduct_smul];exact mul_comm _ _)

end NR15.Tier.Wire
