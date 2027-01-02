import NR15.Exception.Base

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Exception.Kernel

open NR53 NR15.Compact NR15.Scatter Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r M i j e : ℕ}
  {A B X Y V : Grid F} {p : Mem ℕ} {D : Directory}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ}
  {r₀ l₀ N₀ H₀ b₀ k₀ s₀ t₀ : ι → ℕ} {p₀ : ι → Mem ℕ}
  {A₀ X₀ Y₀ : ι → Grid F} {D₀ : ι → Directory}




theorem edge (n b : ℕ) : NR15.Root.Bands.count n b * b ≤ n + b := by
  rw [NR15.Root.Bands.count,Nat.succ_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self n b) _

namespace Bounds

variable (z : Bounds N H b k r l s)
include z

theorem tiles (h : a*b ≤ r+b) :
    a * NR15.Root.Bands.count l (b*b) * b^3 ≤ 6*N*b :=
  calc
    _ = (a*b)*(NR15.Root.Bands.count l (b*b)*(b*b)) := by ring
    _ ≤ (r+b)*(l+b*b) := Nat.mul_le_mul h (edge _ _)
    _ = r*l + r*(b*b) + l*b + (b*b)*b := by ring
    _ ≤ 2*N*b + 2*N*b + N*b + N*b := by
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add z.area z.room)
        (Nat.mul_le_mul_right _ z.cols)) (Nat.mul_le_mul_right _ z.square)
    _ = _ := by ring

omit z in
theorem count_short (a : ℕ) : NR15.Root.Bands.count a (a+1)*b ≤ r+b := by
  rw [NR15.Root.Bands.count,Nat.div_eq_of_lt (Nat.lt_succ_self a),zero_add,one_mul]
  omega

theorem limit_scale : b ≤ H*H := z.limit.trans (Nat.le_mul_of_pos_left _ (z.pos.trans_le z.limit))

theorem total_fee (d : 0 ≤ δ) (h : a*b ≤ r+b) :
    (a:ℝ) * (NR15.Root.Bands.count l (b*b) * fee δ b k) ≤
      (6 * unitFee δ) * bill δ N H b k := by
  have e : (a:ℝ) * NR15.Root.Bands.count l (b*b) * (b:ℝ)^3 ≤ 6*N*b := by
    exact_mod_cast z.tiles h
  have q := Real.rpow_le_rpow (Nat.cast_nonneg b) (Nat.cast_le.mpr z.limit_scale) d
  rw [fee,scale,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]
  calc
    _ = unitFee δ * ((a:ℝ) * NR15.Root.Bands.count l (b*b) * (b:ℝ)^3) * k * (b:ℝ)^δ := by
      unfold unitFee
      push_cast
      ring
    _ ≤ unitFee δ * ((6:ℝ)*N*b) * k * (((H*H:ℕ):ℝ)^δ) := by
      have : 0 ≤ unitFee δ := by unfold unitFee; positivity
      gcongr
    _ = _ := by unfold bill; ring

end Bounds


end NR15.Exception.Kernel
