import NR15.Tier.ControlFee
/-! Bounds for a restricted cell. The shared file still costs
one scan of the global directory. All other dimensions involve
only local rows and pairs. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal
open NR53 NR53.Phys NR15.Digit
open NR53.Phys.Bands.Level.Print (search search_pos)
variable {F : Type} [Field F] [DecidableEq F] {x : Hand F}
  {σ S : ℝ} {R N k m d a : ℕ}

namespace Limit
variable (g : Limit x R N S) (z : rows x + 1 ≤ a) (l : 3/2 ≤ σ)
include g z

/-- The dimension-only estimates for an isolated cell do not
inspect the file length. Apply them with that field suppressed. -/
private def dimensions (x : Hand F) : Hand F :=
  (x.1,root x,addr x,charge x,(0,(file x).2),(fields x).2)

private theorem dims : Limit (dimensions x) a N S :=
  ⟨g.pos,z,g.top,Nat.zero_le _,g.find⟩

theorem quarter_local {D : ℕ} (v : D ≤ 17*a) :
    Panel.rate D (rack x) (2*pairs x) ≤
      30634 * ((a:ℝ)^(3/2:ℝ)*pairs x) :=
  (g.dims z).quarter v

include l
theorem local_ratio (d : ℕ) : (a:ℝ)^(3/2:ℝ) ≤ ratio σ d a N S :=
  (g.dims z).ratio_lo l d

theorem local_price (h : Priced x) (p : 0 < rows x) (d : ℕ) :
    Sector.priceOut (Sector.format (data x)) ≤
      1152 * (ratio σ d a N S * pairs x) := by
  have e : (rows x:ℝ) ≤ (a:ℝ)^σ :=
    (Nat.cast_le.mpr (Nat.le_of_succ_le z)).trans
      (Real.self_le_rpow_of_one_le (g.dims z).r1 (by linarith))
  have t : search (board x) ≤ (logFactor (N+a):ℝ)^d + S :=
    g.find.trans (le_add_of_nonneg_left (by positivity))
  have u := mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e
    (show 0 ≤ (24:ℝ)*48 by norm_num)) (Nat.cast_nonneg (α:=ℝ) (pairs x))) t
    (zero_le_one.trans (search_pos _)) (by positivity)
  apply le_trans (h.prepare p).price_bound
  exact u.trans_eq (by unfold ratio;ring)

theorem local_cost (h : Priced x) (v : 5 ≤ d) (y : k+1 ≤ d) (w : m ≤ d) :
    branchFee σ k m x ≤
      31795 * ((ratio σ d a N S + R*S) * (pairs x+(1:ℝ))) := by
  let B := ratio σ d a N S * pairs x
  have a₀ := (g.dims z).r1
  have s₀ := g.s1
  have n : 0 ≤ ratio σ d a N S :=
    (show (0:ℝ) ≤ (a:ℝ)^(3/2:ℝ) by positivity).trans (g.local_ratio z l d)
  have nn : 0 ≤ B := mul_nonneg n (Nat.cast_nonneg _)
  have b : (if 0 < rows x then branchWork σ k m x else 0) ≤ 1155 * B := by
    split
    next p =>
      have e : Sector.priceOut (Sector.format (data x)) ≤ 1152*B := g.local_price z l h p d
      have r : rate σ 1 (rows x) (pairs x) ≤ B := (g.dims z).rate_cap l (show 1 ≤ d by omega)
      have t : rate σ (k+1) (rows x) (pairs x) ≤ B := (g.dims z).rate_cap l y
      have u : rate σ m (rows x) (pairs x) ≤ B := (g.dims z).rate_cap l w
      unfold branchWork
      linarith only [e,r,t,u]
    exact mul_nonneg (by norm_num) nn
  have i : expense x ≤ 30639 * B := (g.dims z).plot l v
  have j : ((file x).1:ℝ) ≤ R*S :=
    (Nat.cast_le.mpr g.wires).trans (le_mul_of_one_le_right (by positivity) s₀)
  have w₀ : B + R*S ≤ (ratio σ d a N S + R*S) * (pairs x+(1:ℝ)) := by
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) n)
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (by positivity)))
  unfold branchFee
  linarith only [w₀,nn,b,i,j,Nat.cast_nonneg (α:=ℝ) (file x).1]

end Limit
end NR15.Tier.Deal

