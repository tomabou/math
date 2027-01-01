import FastLDMI.Window.Gate

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan Polar Bundle Arbor Motion
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype U] [DecidableEq U] {h i j k : V} {B : Matrix V V K}
  {L M : Polar.Change V K} {P : Tier.Book V K} {Y : Tier.Bin V K} {θ : ℤ} {x y : Store V K} {d : Decision V K}
  {u : ℤ} {f g : V → K} {t : Finset V} {z : Trace (H V)}

/-! # Leading coordinates of the inverse update at the bottom of a branch -/
def up (x : Store V K) := lead x.q x.q (undo x).back

omit [Fintype V] in
theorem up_eq (x : Store V K) (i j : V) :
    up x i j = (if i = j then 1 else 0) + (if i = x.m j then shear x j else 0) := by
  simp only [up,lead_apply,Decision.back,Decision.mix,sub_apply,one_apply,of_apply,
    shear,show (undo x).group = x.m from rfl]
  by_cases u : i = x.m j
  · subst i
    by_cases v : x.m j = j
    · rw [v]
      simp [sub_eq_add_neg]
    simp [v,sub_eq_add_neg]
  by_cases v : i = j
  · subst i
    simp [u,Ne.symm u]
  simp [u,Ne.symm u,v]

theorem multiply_up (x : Store V K) (B : Matrix V V K) (i j : V) :
    (B * up x) i j = B i j + B i (x.m j) * shear x j := by
  rw [Matrix.mul_apply]
  simp only [up_eq,mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib,
    sum_ite_eq',mem_univ,if_true]

theorem up_multiply (x : Store V K) (B : Matrix V V K) (i j : V) :
    ((up x)ᵀ * B) i j = B i j + shear x i * B (x.m i) j := by
  rw [Matrix.mul_apply]
  simp only [transpose_apply,up_eq,add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib,
    sum_ite_eq',mem_univ,if_true]

omit [Fintype V] in
theorem shear_fixed (a : x.m h = h) : shear x h = 0 := by
  simp [shear,Decision.rate,show (undo x).group = x.m from rfl,a]

omit [Fintype V] in
theorem shear_none (a : below x i = none) : shear x i = 0 := by
  simp [shear,Decision.rate,undo,a]

end
end FastLDMI.Gliding
