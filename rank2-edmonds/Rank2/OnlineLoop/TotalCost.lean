import Rank2.UniformForest.SettleWidth

/-! Compare the combined prices of one settlement to the budget used
at the transition. Only the two rename bounds require rescaling the
argument of the logarithm. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 6000
namespace Rank2.UniformForest.Interior.Handover.Settle
open Online Forest Forest.Epoch Queue UniformDense OnlineRename

theorem short (m : ℕ) :
    limit (4*width m+1) ≤ limit (m+1)+3 := by
  have h : limit (4*width m+1) ≤ limit (2*(2*(2*(m+1)))) :=
    limit_mono (by unfold width; omega)
  have h₁ := twice (m+1)
  have h₂ := twice (2*(m+1))
  have h₃ := twice (2*(2*(m+1)))
  omega

theorem mainPrice (m : ℕ) :
    cost (4*width m) ≤ 32768*(5*(m+1))*(limit (m+1)+3) :=
  Nat.mul_le_mul (Nat.mul_le_mul_left _ (by unfold width; omega)) (short m)

theorem totalReserve (m t : ℕ) : localPrice m t+4096*(m+1)+1 ≤ price m t := by
  have hs := mainPrice m
  have h₀ : cost (width m) ≤ cost (4*width m) := cost_mono (by omega)
  have h₁ := Nat.mul_le_mul_left m (limit_mono (show m ≤ m+1 by omega))
  have h₂ : OnlineLocal.price m = 128*limit (m+1) := by
    unfold OnlineLocal.price OnlineLocal.Sparse.levels limit
    rfl
  have h₃ : 1 ≤ limit (m+1) := by unfold limit; omega
  have h₄ := Nat.mul_le_mul_left m h₃
  have h₅ := Nat.mul_le_mul_left (limit (m+1)) h₃
  have h₆ := Nat.mul_le_mul_left (limit (m+1)^2) h₃
  have h₇ := Nat.mul_le_mul_left m h₅
  have h₈ := Nat.mul_le_mul_left m h₆
  unfold localPrice proceedCost Saved.groupedW budget allot
    Main.stretchW Main.pairW Budget.tally Budget.reading
    full exiting closing loading argument
    Catalog.charge Subfamily.buildW Slots.buildW fillW OnlineMeter.allowance price
  rw [h₂]
  ring_nf at hs h₀ h₁ h₃ h₄ h₅ h₆ h₇ h₈ ⊢
  omega

theorem totalCost (m t : ℕ) : localPrice m t ≤ price m t :=
  Nat.le_trans (Nat.le_add_right _ _) ((Nat.le_add_right _ _).trans (totalReserve m t))

end Rank2.UniformForest.Interior.Handover.Settle
