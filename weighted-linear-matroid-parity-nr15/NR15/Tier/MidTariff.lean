import NR15.Tier.MidExit
/-! Translate the local width, release and flip charges to the same
digit scale as the high and final bands. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Mid
open NR53 NR53.Snapshot NR15.Digit NR15.Flag NR15.Flag.Tail
open NR15.Tier.Study (span radius radius_bound)
open Finset
variable {F : Type} [Field F] [DecidableEq F] {σ δ : ℝ}
  {t : Stage F} {h b q f n d k l g u a j m : ℕ}
  {V W : t.Snapshot} {X Y : Selection t.pairs} {B C : Counts}

open Engine

def logs (t : Stage F) := logFactor (200*(span t) + (Late.major (radius t)))
def unit (δ : ℝ) (d : ℕ) (t : Stage F) :=
  ((Late.major (radius t)):ℝ)^δ * (span t) * (logs t:ℝ)^d
def budget (δ : ℝ) (d n f : ℕ) (t : Stage F) :=
  unit δ d t * capacity t n f
def fee (δ : ℝ) (d : ℕ) (t : Stage F) (m : ℕ) :=
  unit δ d t * (↑((radius t)*(radius t)+m:ℕ):ℝ)

theorem radius_pos (t : Stage F) : 0 < (radius t) := Nat.succ_pos _
theorem major_pos (t : Stage F) : 1 ≤ (Late.major (radius t)) := by
  have := radius_pos t
  exact Nat.succ_le_of_lt (by unfold Late.major; positivity)
theorem span_pos (t : Stage F) : 1 ≤ (span t) := by
  have := t.bounds
  unfold span
  omega
theorem logs_pos (t : Stage F) : 0 < logs t := logFactor_pos _
theorem cap_basic (t : Stage F) (n f : ℕ) :
    (radius t)*(radius t)*(radius t) ≤ capacity t n f := by
  have z := radius_pos t
  have u : (radius t) ≤ spanCap t.rows (radius t) n := (Nat.le_mul_of_pos_left _ (by omega : 0 < n+2)).trans
    (Nat.le_mul_of_pos_right _ (logFactor_pos _))
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by positivity))) u

variable (p : 0 < δ)
include p

theorem one_unit (t : Stage F) (d : ℕ) : 1 ≤ unit δ d t :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by exact_mod_cast major_pos t) p.le)
      (by exact_mod_cast span_pos t))
    (one_le_pow₀ (by exact_mod_cast logs_pos t))

theorem one_fee (t : Stage F) (d m : ℕ) : 1 ≤ fee δ d t m := by
  have := radius_pos t
  exact one_le_mul_of_one_le_of_one_le (one_unit p t d) (Nat.one_le_cast.mpr (show 0 < radius t*radius t+m by positivity))

theorem one_budget (t : Stage F) (d n f : ℕ) : 1 ≤ budget δ d n f t := by
  have := radius_pos t
  exact one_le_mul_of_one_le_of_one_le (one_unit p t d)
    (Nat.one_le_cast.mpr ((show 0 < (radius t)*(radius t)*(radius t) by positivity).trans_le (cap_basic t n f)))

theorem logarithm (t : Stage F) (d n f : ℕ) :
    (logFactor t.rows:ℝ) ≤ budget δ d n f t := by
  apply le_trans _ (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_unit p t d))
  have := radius_pos t
  rw [Nat.cast_le]
  unfold capacity spanCap
  exact (Nat.le_mul_of_pos_left _ (show 0 < (n+2)*(radius t) by positivity)).trans
    (Nat.le_mul_of_pos_left _ (by positivity))

def factor (n c : ℕ) := 600000*c*(n+2)

omit p in
private theorem scale_factors
    (R N J L f n h d k j : ℕ)
    (e : f+1 ≤ k*L^j) (y : J ≤ L)
    (b : (↑(h*h:ℕ):ℝ)*h ≤ (R:ℝ)^(3/2:ℝ)) (v : 0 < (R:ℝ)) (δ : ℝ) :
    (R:ℝ)^δ * N * (L:ℝ)^d * (↑(600000*(f+1)*h*h*((n+2)*h*J):ℕ):ℝ) ≤
      (factor n k:ℝ)*( (R:ℝ)^(3/2+δ) * (↑(200*N:ℕ):ℝ) * (L:ℝ)^(d+j+1)) := by
  have w := mul_le_mul b
    (Nat.cast_le (α:=ℝ) |>.mpr (show N ≤ 200*N by omega))
    (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have g : (↑(f+1:ℕ):ℝ)*J ≤ (k:ℝ)*(L:ℝ)^j*L := by
    exact_mod_cast Nat.mul_le_mul e y
  have s := mul_le_mul w g (by positivity) (by positivity)
  have z := mul_le_mul_of_nonneg_left s (show
    0 ≤ (600000:ℝ)*(↑(n+2:ℕ):ℝ)*(R:ℝ)^δ*(L:ℝ)^d by positivity)
  unfold factor
  rw [Real.rpow_add v,pow_succ,pow_add]
  push_cast at z ⊢
  linarith only [z]

omit p in
theorem bounded (e : f+1 ≤ k*(logs t)^j) (d n : ℕ) :
    budget δ d n f t ≤ (factor n k:ℝ)*rate (3/2+δ) (d+j+1) (Late.major (radius t)) (200*(span t)) := by
  have y : logFactor t.rows ≤ logs t :=
    logFactor_mono (by unfold Late.major;have := radius_bound t;omega)
  exact scale_factors (Late.major (radius t)) (span t) _ _ _ n _ d _ _ e y
    (Late.basic _) (Nat.cast_pos.mpr (major_pos t)) δ

theorem debit_total (e : f+1 ≤ k*(logs t)^j) (d n : ℕ)
    (s : 3/2+δ ≤ σ) {i : ℕ} (m : d+j+1 ≤ i) :
    budget δ d n f t ≤ ↑(factor n k*Digit.scale (3/2+δ) 72000 (d+j+1))*t.bill σ i := by
  rw [Nat.cast_mul,mul_assoc]
  refine (bounded (δ:=δ) e d n).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have w := Digit.rate_le (d+j+1) (show 0 ≤ 3/2+δ by linarith)
    (Late.major_bound t) (Tier.Study.high_bound t).2.2
  exact w.trans (mul_le_mul_of_nonneg_left (Digit.rate_mono t.pos s m) (by positivity))

end NR15.Mid

