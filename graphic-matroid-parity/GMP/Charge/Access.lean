import GMP.Charge.Degree

/-! # Price of a physical entry and its three uses in a day -/

namespace GMP.Charge

open GMP.Panels GMP.Queries GMP.Structures
open GMP.Panels.FrozenChart (batchWidth)
open GMP.Records.Estimate (budget)
open GMP.Records.Middle (threes)
open GMP.Search GMP.Search.Ordered.Input

variable {W E Y : Type} {n m k cap j c r b u p g f d d₀ a₀ : ℕ}
  {F : Thick.Device W E} {sys : Posts.System Tracks.Badge Y}
  {rate : ℕ → ℕ} {K : ℝ}

noncomputable def access (F : Thick.Device W E) (n m d₀ : ℕ) :=
  d₀*batchWidth n m + Console.quote F n

def factor (d₀ a₀ : ℕ) := 3*(11*d₀+1)+a₀+14

theorem Degree.entry (cost : Degree sys F rate j) (sh : Budget.Shape n m k) (d₀ a₀ : ℕ) :
    3*access F n m d₀ + a₀ + 14 ≤ factor d₀ a₀ * budget n j := by
  have pay := cost.pays n
  have b : batchWidth n m ≤ 11*budget n j := by
    have := sh.depth
    unfold batchWidth
    omega
  have x := Nat.mul_le_mul_left d₀ b
  have y := Nat.le_mul_of_pos_right a₀ (show 0 < budget n j by omega)
  rw [access,Console.quote,factor]
  ring_nf at x y ⊢
  omega

theorem Degree.entry_real (cost : Degree sys F rate j) (sh : Budget.Shape n m k)
    (range : Shelf.Mode.Range .third n (2*k+1)) (d₀ a₀ : ℕ) :
    ((3*access F n m d₀ + a₀ + 14:ℕ):ℝ) ≤
      (factor d₀ a₀:ℝ)*3^j * Budget.scalar n (2*k+1) j := by
  apply (Nat.cast_le.mpr (cost.entry sh d₀ a₀)).trans
  rw [Nat.cast_mul,mul_assoc]
  have a := threes sh range
  exact mul_le_mul_of_nonneg_left (Records.Middle.units sh.vertices a.lo a.hi j) (by positivity)

end GMP.Charge
