import FastLDMI.TS2.Rates.Inflation
import FastLDMI.TS2.Chip.Limit
import FastLDMI.TimeSplit.PanelCost
import FastLDMI.Global.Join.Factors

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Rates
open Numeric.Dispatch Scaling
set_option synthInstance.maxSize 1800
variable {K : Type} [Field K] [DecidableEq K] {N a m h c E T n k l i b r u v f M H L C D : ℕ}
  {δ γ ε : ℝ} {q : Global.Arithmetic δ}

def stretch (N : ℕ) := 1024*(depth N+1)

theorem cap_eq (N a : ℕ) : cap N a = stretch N*(a+1) := rfl
theorem stretch_pos (N : ℕ) : 0 < stretch N := by unfold stretch;positivity

theorem cap_low (N a : ℕ) : 16*(a+1) ≤ cap N a :=
  Nat.mul_le_mul_right _ (show 16 ≤ stretch N by unfold stretch;omega)

theorem cap_high (p : 0 < N) (s : a ≤ 12*N) : cap N a ≤ 1000000000000*N^2 := by
  have h := bits_le p
  have b : stretch N ≤ 3000000000*N := by unfold stretch depth largeLimit;omega
  rw [cap_eq]
  refine (Nat.mul_le_mul b (show a+1 ≤ 13*N by omega)).trans ?_
  rw [mul_mul_mul_comm]
  rw [←sq]
  exact Nat.mul_le_mul_right _ (by decide)

theorem tree_levels (s : m ≤ 12*N) : m+m ≤ 2^depth N := by
  have x : 5+bits N ≤ depth N := by unfold depth bits;have := limit_log N; omega
  have v := bits_cover N
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) x)
  rw [pow_add]
  omega

/-- Numeric majorants only. The factory does not read either C or L. -/
structure Account (q : Global.Arithmetic δ) (N h C L : ℕ) : Prop where
  pos : 0 < N
  matrix : ∀ n, n ≤ 1000000000000*N^2 →
    TimeSplit.factor q.schur δ n ≤ C ∧ TimeSplit.fee q.menu δ n ≤ C
  coins : 1000000 ≤ L
  base : C ≤ L
  clock : 4*(C+128)*stretch N^2 ≤ L
  levels : depth N ≤ L
  rate : Strip.rate (3*C) (depth N) ≤ L
  query : Flat.factor (depth N) ≤ L
  launch : Gliding.Epoch.rate q.menu δ (12*N) ≤ L
  history : h ≤ L

theorem Account.localize (u : Account q N h C L)
    (s : a ≤ 12*N) (d : m ≤ 16*(a+1)) :
    TimeSplit.factor q.schur δ m ≤ C ∧ TimeSplit.fee q.menu δ m ≤ C :=
  u.matrix m (d.trans ((cap_low N a).trans (cap_high u.pos s)))

theorem Account.paid (u : Account q N h C L) (a c : ℕ) :
    span a c ≤ L*span a c := Nat.le_mul_of_pos_left _ (by have := u.coins;omega)

end Rates
end
end FastLDMI.TS2
