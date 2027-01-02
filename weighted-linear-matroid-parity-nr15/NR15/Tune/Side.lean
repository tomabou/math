import NR15.Tune.Ratio

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tune

open NR53 NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type} {δ : ℝ}
  {i j k h m q n R w s y g u v r : ℕ} {t : Stage F}

namespace Design
variable (v₀ : Design)
local notation "Y₀" => v₀.Y R
local notation "P₀" => v₀.P R
local notation "g₀" => v₀.G R
local notation "C" => v₀.K
local notation "d₀" => v₀.d
local notation "D₀" => v₀.D
local notation "A₀" => v₀.a R w
local notation "H₀" => v₀.H R
local notation "M₀" => v₀.M R w

theorem rank_w (e : cutoff R < w) : R.sqrt < w := by
  have a := Nat.sqrt_le_self R
  unfold cutoff at e
  omega

theorem rank_sq (e : cutoff R < w) : R ≤ w*w :=
  (Nat.lt_succ_sqrt _).le.trans (Nat.mul_le_mul (rank_w e) (rank_w e))

theorem cap_le (e : cutoff R < w) (r : 0 < R) : cap R w ≤ 4*R := by
  have a := rank_w e
  have b : R / w < R.sqrt + 1 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    exact (Nat.lt_succ_sqrt _).trans_le (Nat.mul_le_mul_left _ a)
  have c : side R w ≤ R.sqrt + 1 := by unfold side;omega
  refine (Nat.mul_le_mul c c).trans ?_
  rw [Nat.succ_mul,Nat.mul_succ]
  have := Nat.sqrt_le R
  have := Nat.sqrt_le_self R
  omega

theorem side_len (e : 0 < w) : 0 < side R w ∧ R ≤ w*side R w :=
  ⟨Nat.succ_pos _,side_span e⟩

theorem stored_width (i : ℕ) :
    M₀ i * M₀ i = g₀^4 * (cap R w * P₀^i) := by
  unfold M cap P
  rw [← pow_mul, mul_comm 2 i,pow_mul]
  ring

theorem stretch (e : cutoff R < w) (r : 0 < R) (u : i ≤ d₀) :
    M₀ i ≤ H₀ := by
  have p := Nat.pow_le_pow_right (v₀.Ppos R) u
  have y := Nat.mul_le_mul_left (g₀^4) (Nat.mul_le_mul (cap_le e r) (p.trans (v₀.scale_le r)))
  rw [← v₀.stored_width] at y
  have b : 4 ≤ g₀^5 := le_trans (show 4 ≤ g₀ by have := v₀.big R;omega)
    (Nat.le_self_pow (by decide : (5:ℕ) ≠ 0) _)
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _)
  rw [sq,sq]
  refine y.trans ?_
  unfold H
  calc
    _ = 4*(g₀^5*R*R) := by ring
    _ ≤ g₀^5*(g₀^5*R*R) := Nat.mul_le_mul_right _ b
    _ = _ := by ring

end Design

end NR15.Tune
