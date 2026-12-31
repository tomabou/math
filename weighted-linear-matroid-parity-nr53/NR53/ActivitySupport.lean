import NR53.PeelForm
import NR53.HotStage
import NR53.Continue

/-! The predecessor coordinate of a nonzero projected response must have a nonzero contributor of exactly the same price and side in its own former group. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Activity
open Finset Classical Skew.Hubs Stages
variable {I : Type} [Fintype I] [DecidableEq I] {M : Finset I}
  {a b c : Stage I} {i j : I} {f g : I → I}

open Matrix Skew Wedge

variable {F : Type} [Field F] {p s : I → ℤ} {z u : I → F}
  {L : (I → F) →ₗ[F] (I → F)}

theorem source (t : Shear p s f u L) (v : f i = i)
    (e : offsetMap f (supportAt p f u) z i ≠ 0) :
    ∃ j, f j = i ∧ p i = p j ∧ s i = s j ∧ z j ≠ 0 := by
  rw [offsetMap,Matrix.toLin'_apply,mulVec,dotProduct] at e
  obtain ⟨j,_,h⟩ := exists_ne_zero_of_sum_ne_zero e
  obtain ⟨r,y⟩ := mul_ne_zero_iff.mp h
  by_cases b : i = j
  · subst j;exact ⟨i,v,rfl,rfl,y⟩
  have m : f j = i := by
    by_contra q
    exact r (by simp [Skew.axis,b,Ne.symm q])
  have k : p i = p j := by
    by_contra q
    exact r (by simp [Skew.axis,b,supportAt,m,q])
  have d : u j ≠ 0 := by
    intro q
    exact r (by simp [Skew.axis,b,supportAt,q])
  exact ⟨j,m,k,m ▸ (t.same _ d).2,y⟩

end NR53.Activity
