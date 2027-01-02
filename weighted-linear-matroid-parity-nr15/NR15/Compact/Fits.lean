import NR15.Compact.Trim

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Compact

open NR53 NR15.Shear Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {n i j k l t u N D H b c : ℕ} {δ : ℝ}
  {g : Mem Bool} {x : Chart F} {A : Grid F} {q : Grid ℤ}
variable {d : Directory}


namespace Closed
variable (y : Closed d x)
include y

theorem loose (a : Loose x q) :
    Loose (trim d x) (fun k i => q k (row d i)) := by
  constructor
  · intro k h i l u
    apply a.fixed _ h _ (y.valid _ l).1
    intro v
    apply u
    change i < count d at l
    rw [in_tip (x:=x) _ h,pointer,v,ite_eq_left (y.valid _ l).2,y.left _ l]
  intro k h i l u
  rw [in_coef _ (show i < count d from l)] at u
  exact a.cover k h _ (y.valid _ l).1 u

theorem fits (u₀ : Fits x N c D) : Fits (trim d x) N c D := by
  have a := y.toRuns.bound
  obtain ⟨q,v⟩ := u₀.witness
  refine ⟨y.regular u₀.toRegular,⟨_,y.loose v⟩,u₀.depth,u₀.pos,u₀.inner,?_,
    u₀.horizontal,a.trans u₀.vertical⟩
  exact (min_le_min le_rfl a).trans u₀.width

theorem held (e : i < size x) (v : ¬mask d i) (h : k ≤ len x) :
    step x k i = old x i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have a : coef x i k = 0 := by
      by_contra m;exact v (y.live _ h i e m).1
    ext j
    change step x k i j + coef x i k * step x k (tip x k) j = _
    rw [a,zero_mul,add_zero,ih (by omega)]
end Closed


end NR15.Compact
