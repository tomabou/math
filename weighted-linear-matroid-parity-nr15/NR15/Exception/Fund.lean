import NR15.Exception.RectExponent
import NR15.Exception.TileCount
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


def rate (δ : ℝ) := 6 * unitFee δ + 1000
def pool (N b k : ℕ) : ℕ := 1000*N*b*k

def fund (δ : ℝ) (N H b k : ℕ) := rate δ * bill δ N H b k

theorem fee_pos (δ : ℝ) : 0 ≤ unitFee δ := by unfold unitFee; positivity

theorem release {Z Y : Type} {a : ι → Z} {f : ι → Y}
    (h : Paid F a f (fun i => fund δ (N₀ i) (H₀ i) (b₀ i) (k₀ i))) :
    Paid F a f (fun i => bill δ (N₀ i) (H₀ i) (b₀ i) (k₀ i)) := by
  obtain ⟨c,hc⟩ := exists_nat_gt (rate δ)
  apply h.grow c
  intro i
  exact mul_le_mul_of_nonneg_right hc.le (by unfold bill; positivity)

namespace Bounds
variable (z : Bounds N H b k r l s)
include z

theorem positive : 0 < N :=
  (Nat.mul_pos z.pos z.pos).trans_le z.square

theorem bottom : 1 ≤ pool N b k := by
  have := z.pos
  have := z.marks
  have := z.positive
  unfold pool
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

theorem raw (d : 0 ≤ δ) : ((pool N b k):ℝ) ≤ fund δ N H b k := by
  have a : 1 ≤ H*H := Nat.mul_pos (z.pos.trans_le z.limit) (z.pos.trans_le z.limit)
  have e := Real.one_le_rpow (Nat.one_le_cast.mpr a) d
  have v : (1000:ℝ) ≤ rate δ := le_add_of_nonneg_left (mul_nonneg (by norm_num) (fee_pos δ))
  unfold fund pool bill
  push_cast only [Nat.cast_mul,Nat.cast_ofNat] at *
  have q : (0:ℝ) ≤ rate δ := by linarith
  calc
    _ = (1000:ℝ)*(1*N*b*k) := by ring
    _ ≤ _ := by gcongr

theorem big (d : 0 ≤ δ) : 1 ≤ fund δ N H b k :=
  (Nat.one_le_cast.mpr z.bottom).trans (z.raw d)

theorem tiles_fund (d : 0 ≤ δ) (h : a*b ≤ r+b) :
    (a:ℝ)*(NR15.Root.Bands.count l (b*b) * fee δ b k) ≤ fund δ N H b k :=
  (z.total_fee d h).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1000)) (by unfold bill; positivity))

end Bounds


end NR15.Exception.Kernel
