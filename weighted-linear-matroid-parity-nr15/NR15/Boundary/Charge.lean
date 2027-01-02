import NR15.Boundary.Check

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Boundary


open NR53 NR53.Snapshot NR53.Branched NR53.Forest NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j f m h : ℕ} {u : Port.Data F} {x : Digit.Frame F}
  {V W : t.Snapshot} {X Y : Selection t.pairs} {S₀ : Selection t.rows}

def allowance (n : ℕ) (t : Stage F) := (n+1)*radius t
def feeAt (δ : ℝ) (n : ℕ) (t : Stage F) :=
  Station.rate δ (radius t) (span t) (allowance n t)
def delay (t : Stage F) := logFactor (200*span t)
def credit (n : ℕ) := (n+1)*10^12

theorem square (t : Stage F) :
    Station.Shape t (radius t) (span t) (radius t) :=
  ⟨(radius_bound t).1, (radius_bound t).2.2,
    Nat.le_mul_of_pos_left _ (radius_pos t),le_rfl⟩

theorem permitted (n : ℕ) (t : Stage F) : radius t ≤ allowance n t :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem lag_le (t : Stage F) : delay t ≤ 72001*t.limit 1 :=
  Tier.Study.scaled_lag t le_rfl

theorem weigh (a : ℝ) {M N L K C : ℕ} (g : 0 ≤ a)
    (b : M ≤ C*(N * L^6 * K)) :
    a * M ≤ (C:ℝ) * (a*N*L^6*K) := by
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr b) g).trans ?_
  push_cast
  exact le_of_eq (by ring)

theorem price_le (δ : ℝ) (n : ℕ) (t : Stage F) :
    feeAt δ n t ≤ credit n * budget δ 6 0 0 t := by
  have g : logFactor (200*span t) ≤ logs t := logFactor_mono (Nat.le_add_right ..)
  have y : 10^12*(radius t*radius t)*span t*allowance n t*logFactor (200*span t)^6 ≤
      credit n * (span t * logs t ^ 6 * Engine.capacity t 0 0) := by
    apply le_trans _ (Nat.mul_le_mul_left (credit n) (Nat.mul_le_mul_left _ (cap_basic t 0 0)))
    apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left g 6))
    exact le_of_eq (by unfold credit allowance; ring)
  exact weigh ((Late.major (radius t):ℝ)^δ) (Real.rpow_nonneg (Nat.cast_nonneg _) _) y

theorem toll_le (p : 0 < δ) (t : Stage F) : toll t ≤ fee δ 0 t 0 := by
  have v : (1:ℝ) ≤ (Late.major (radius t):ℝ)^δ :=
    Real.one_le_rpow (by exact_mod_cast major_pos t) p.le
  simp only [toll,fee,Mid.unit,pow_zero,mul_one,add_zero]
  rw [mul_assoc (span t),Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (by positivity) v) (Nat.cast_nonneg _)


end NR15.Boundary
