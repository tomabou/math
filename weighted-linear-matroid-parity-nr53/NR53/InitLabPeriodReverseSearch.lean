import NR53.InitLabPeriodReverseRates
import NR53.RatioRestart
import NR53.InitLabPeriodReverseValid
import NR53.TieLabStockLarge

/-! The broad matrix charge is covered by fifteen powers. The estimate retains the fixed scaling of the actual restart procedure. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Front Phys Ordinary UpperFile Wedge Spin Spin.Deferred Recovery.Extract Substitute.Pool
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {Q : I → ℕ} {N u rank H d r m n : ℕ} {δ : ℝ}
namespace Bound
namespace Reversal
variable {a : Reversal F} {x : I → Reversal F}

section
variable {M : ℕ}

theorem large_power (e : 0 < δ) (t : δ ≤ 1/2) (h : 1 ≤ u) (k : rank ≤ u^12) :
    ((100*rank:ℕ):ℝ)^(5/4+δ : ℝ) ≤
      10000 * ((u:ℝ)^15 * ((u^12:ℕ):ℝ)^δ) := by
  have g : (100:ℝ)^(5/4+δ : ℝ) ≤ 10000 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 100)
      (show 5/4+δ ≤ (2:ℝ) by linarith)).trans ?_
    norm_num
  have j : 0 < ((u^12:ℕ):ℝ) := Nat.cast_pos.mpr (pow_pos h _)
  calc
    _ ≤ ((100:ℝ)*((u^12:ℕ):ℝ))^(5/4+δ : ℝ) := by
      apply Real.rpow_le_rpow (by positivity) _ (by linarith)
      rw [Nat.cast_mul,Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr k) (by norm_num)
    _ = (100:ℝ)^(5/4+δ : ℝ) * ((u:ℝ)^15 * ((u^12:ℕ):ℝ)^δ) := by
      rw [Real.mul_rpow (by norm_num) j.le,Real.rpow_add j,
        NR53.Interval.price_eq (i:=15) _ (by norm_num),Nat.cast_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_right g (by positivity)

theorem slow_rate (e : 0 < δ) (t : δ ≤ 1/2) (h : 1 ≤ u) (k : rank ≤ u^12)
    (p : 200*N ≤ M) :
    Wave.allowance δ rank N ≤ 10000 * ((u:ℝ)^15 * NR53.Interval.rate δ u M) := by
  have a := large_power e t h k
  have w : ((200*N:ℕ):ℝ) ≤ M := Nat.cast_le.mpr p
  have l : (logFactor (200*N):ℝ) ≤ logFactor M := Nat.cast_le.mpr (logFactor_mono p)
  unfold Wave.allowance Rounds.trimmedPage
  apply le_trans (mul_le_mul_of_nonneg_right (WideChoice.use_plain ..) (sq_nonneg _))
  rw [wideTime,show 9/4+δ-1 = (5/4+δ:ℝ) by ring]
  refine (mul_le_mul (mul_le_mul a w (by positivity) (by positivity))
    (pow_le_pow_left₀ (Nat.cast_nonneg _) l 2) (by positivity) (by positivity)).trans_eq ?_
  unfold NR53.Interval.rate Ordinary.Route.multiplier
  ring

end

/-! Rate a heterogeneous family of reversal executions against scalar weights. A caller may use the actual search ledger to provide these weights. -/
section
variable {r₀ h₀ N₀ M₀ : I → ℕ} {M j : ℕ} {s : Bool}

theorem cost_bound (e : 0 < δ) (t : δ ≤ 1/2) (h : 1 ≤ u) (k : rank ≤ u^12)
    (p : 200*N ≤ M) (small : u^14 ≤ j) (big : s = false → u^15 ≤ j) :
    cost δ u rank N s ≤ 10000 * ((j:ℝ) * NR53.Interval.rate δ u M) := by
  have y := rate_nonneg δ u M
  have m : (u:ℝ)^14 ≤ j := by exact_mod_cast small
  have v : (u:ℝ)^14 * NR53.Interval.rate δ u M ≤ 10000 * ((j:ℝ) * NR53.Interval.rate δ u M) :=
    (mul_le_mul_of_nonneg_right m y).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  apply max_le ((base_rate e h p).trans v)
  cases s with
  | false =>
    have a : (u:ℝ)^15 ≤ j := by exact_mod_cast big rfl
    exact (slow_rate e t h k p).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a y) (by norm_num))
  | true => exact (ordinary_rate δ u p).trans v

end

/-! The same support gain that paid for the broad search pays for the broad reversal. The remaining broad cases are precisely the ones with an observation surcharge. -/
section
open NR53.Interval
variable {k j : ℕ} {w : NR53.Interval.Request F} {s : Bool}

structure Priced (k j u : ℕ) (s : Bool) (w : NR53.Interval.Request F) : Prop where
  same : u = w.2.1
  long : s = false → Stock.InMiddle w.2 → j = 0 → u^8 ≤ 2*w.1.profit (invoke k w)

namespace Priced
variable (q : Priced k j u s w)
include q

theorem ordinary (h : 0 < u) : u^14 ≤ Stock.searchUnits k j w := by
  rw [q.same] at h ⊢
  have b := Stock.short_cost (k:=k) (x:=w) h
  unfold Stock.searchUnits
  omega

theorem broad (h : 0 < u) (z : s = false) : u^15 ≤ Stock.searchUnits k j w := by
  rw [q.same] at h ⊢
  unfold Stock.searchUnits
  by_cases l : j = 0
  · by_cases v : Stock.InMiddle w.2
    · have y := q.long z v l
      rw [q.same] at y
      have t := Stock.large_gain_cost (k:=k) (x:=w) h v y
      omega
    have t := Stock.outside_cost (k:=k) (x:=w) h v
    omega
  exact (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero l)).trans (Nat.le_add_left _ _)

theorem bound {M : ℕ} (e : 0 < δ) (t : δ ≤ 1/2)
    (h : 1 ≤ u) (a : rank ≤ u^12) (m : 200*N ≤ M) :
    cost δ u rank N s ≤ 10000 * Stock.searchCost k δ M j w := by
  have l := cost_bound e t h a m (q.ordinary h) (q.broad h)
  refine l.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [q.same]
  exact le_mul_of_one_le_right
    (mul_nonneg (Nat.cast_nonneg _) (rate_nonneg ..)) (Nat.one_le_cast.mpr (logFactor_pos _))

end Priced

variable {r₀ h₀ N₀ M₀ : I → ℕ}

theorem search_cost (x : I → Reversal F) (e : 0 < δ) (t : δ ≤ 1/2)
    (g : ∀ i, Valid (x i) (r₀ i) (h₀ i) (N₀ i))
    (w : I → NR53.Interval.Request F) (j : I → ℕ)
    (p : ∀ i, 200*N₀ i ≤ M₀ i)
    (q : ∀ i, Priced k (j i) (x i).scale (x i).cargo.short (w i)) :
    Paced F (input ∘ x) (result ∘ x)
      (fun i => Stock.searchCost k δ (M₀ i) (j i) (w i))
      (fun i => logFactor (M₀ i)) := by
  apply ((program x e t g).cap (fun i => logFactor_mono (p i))).grow 10000
  intro i
  rw [Nat.cast_ofNat]
  exact (q i).bound e t (g i).positive (g i).rank_le (p i)

end

end Reversal
end Bound

end NR53.Branched.Rescan.Period
