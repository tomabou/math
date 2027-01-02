import NR15.Anchor.SpecialStart
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Anchor


open NR53 NR53.Snapshot NR53.Branched NR53.Forest NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset NR15.Stairs NR15.Root.Cargo
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phase NR53.Substitute.Pool NR15.Boundary NR15.Ride
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j i p r f N : ℕ}
  {V W : t.Snapshot} {X Y Z K J H : Selection t.pairs} {S S₀ : Selection t.rows}
  {b z : Port.Book F} {h : Pitch} {clocks : Mem ℕ} {y : Bunch F} {m : Chart.Marks F}
  {ν : ℤ}
local notation "A" => t.array.matrix
local notation "R" => radius t
local notation "cost₀" => markedCost t.charge V.marks
open NR15.Root.Solo.Relaunch NR15.Payments NR15.Stairs.Gangway
open NR15.Flag.StaticCost NR15.Flag.Lookahead
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
set_option quotPrecheck false
open NR15.Tune NR15.Ages
variable {u : Port.Data F} {a : Design}
  {ts : ι → Stage F} {us : ι → Port.Data F} {vs : ∀ i, (ts i).Snapshot}

theorem special_multiplier (a : Design) (p : 0 < δ) (t : Stage F) :
    (1200000:ℝ) ≤ Design.overhead δ * (a.G (radius t):ℝ)^100 := by
  have u : 1 ≤ (a.G (radius t):ℝ) := by exact_mod_cast a.Gpos (radius t)
  refine le_trans (b:=Design.overhead δ) ?_
    (le_mul_of_one_le_right (zero_le_one.trans (Design.overhead_pos p)) (one_le_pow₀ u))
  exact le_trans (by norm_num : (1200000:ℝ) ≤ 10^48)
    (le_mul_of_one_le_right (by norm_num) (NR53.Recovery.Mid.Fir.Fast.Rates.one_le p))

theorem special_unit (a : Design) (p : 0 < δ) (t : Stage F) :
    1200000 * (Mid.unit δ 7 t * logFactor t.rows) ≤ a.payrate δ t := by
  have l : 1 ≤ (Mid.logs t:ℝ) := by exact_mod_cast Mid.logs_pos t
  have y : Mid.unit δ 7 t * logFactor t.rows ≤ Mid.unit δ 12 t := by
    unfold Mid.unit
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))
    calc
      _ ≤ (Mid.logs t:ℝ)^7 * Mid.logs t :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Design.log_le t)) (pow_nonneg (Nat.cast_nonneg _) _)
      _ = (Mid.logs t:ℝ)^8 := (pow_succ _ 7).symm
      _ ≤ _ := pow_le_pow_right₀ l (by decide)
  exact mul_le_mul (special_multiplier a p t) y
    (mul_nonneg (zero_le_one.trans (Mid.one_unit p _ _)) (Nat.cast_nonneg _))
    (le_trans (by norm_num) (special_multiplier a p t))

theorem special_cost (a : Design) (p : 0 < δ) (t : Stage F) :
    Mid.budget δ 7 0 0 t ≤ Gangway.fullPay a δ t := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (special_unit a p t)
    (Nat.cast_nonneg (α:=ℝ) (radius t*radius t*radius t)))
  unfold Mid.budget Mid.Engine.capacity Mid.spanCap
  push_cast
  ring

end NR15.Anchor
