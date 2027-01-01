import FastLDMI.Global.Badge.Masks

/-! # Filtered representatives in the ordinary chart -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Badge
open Polar Bundle Arms Arbor Finder
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {X Y : Info V K} {heads : Heads (NamesAt x e)}

namespace Ready
variable (d : Ready P C x L X) (a : Surface P C x L)
    (s : Span C e)
include d a s

theorem grading :
    Shadow.Rows (X.price ∘ e) (x.q ∘ e) (X.transform.submatrix e e) (X.grade.submatrix e e) := by
  constructor
  · intro i j n
    have y : x.m (e j) = x.m (e i) := by
      by_contra f
      exact n (d.blocks (s.mem i) (Ne.symm f)).2.2.1
    exact ((d _ (s.mem i)).grading (a.span s i)).order
      (i := ⟨i,rfl⟩) (j := ⟨j,y⟩) n
  ext i j
  by_cases y : x.m (e j) = x.m (e i)
  · exact congrFun (congrFun ((d _ (s.mem i)).grading (a.span s i)).leading ⟨i,rfl⟩) ⟨j,y⟩
  obtain ⟨t,u⟩ := (d.blocks (s.mem i) (Ne.symm y)).2.2
  simp [lead_apply,t,u]

theorem factors :
    X.transform.submatrix e e = X.physical.submatrix e e * (L.submatrix e e)ᵀ := by
  ext i j
  rw [mul_apply,Bundle.sum (x.m ∘ e),sum_eq_single (x.m (e i))]
  · by_cases y : x.m (e j) = x.m (e i)
    · have z := congrFun (congrFun ((d _ (s.mem i)).factors (a.span s i)) ⟨i,rfl⟩) ⟨j,y⟩
      exact z
    rw [submatrix_apply,(d.blocks (s.mem i) (Ne.symm y)).2.2.1]
    symm
    refine sum_eq_zero fun t _ => mul_eq_zero_of_right _ ?_
    exact not_ne_iff.mp fun n => y ((a.block _ _ (s.mem j) (s.mem t.val) n).trans t.property)
  · intro r _ v
    refine sum_eq_zero fun t _ => mul_eq_zero_of_left ?_ _
    exact (d.blocks (s.mem i) (fun n => v (t.property.symm.trans n.symm))).2.1
  simp

end Ready

end
end FastLDMI.Global.Badge
