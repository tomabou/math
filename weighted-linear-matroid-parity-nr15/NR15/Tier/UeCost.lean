import NR15.Tier.UeAllowed
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Forest.Review
open Finset Matrix Module Skew Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Branched Branched.Refill Postorder Postorder.Split Contacts.Remap Observed
variable {F : Type} [Field F] [DecidableEq F] {n m c l k o d i j a b : ℕ}
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {y : Refill.File F} {vr : Fast.Ranges} {labels : Mem ℕ} {fees : Mem ℤ}
  {e : Fin m ↪ Fin n} {κ : Replace.Packet F}
variable {α β γ ω : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ}
  {Y : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r₀ : Bool} {x z : Fin n} {heads : Mem ℕ} {lit : Mem Bool}
variable [NeZero n]
variable {v : Addresses} {w : Mem Bool} {g : Flip.Board F} {side : Fin n → Bool}
  {J : Matrix (Fin n) (Fin n) F}
variable [NeZero m] {r p h : ℕ} {S : Selection r} {V U : Selection p} {book : Layout p S n}
  {τ : Reprice.Task (↥V) m} {w' : Fin p → ℤ} {L : Prices r h} {init : Fin n → ℤ}
  {mates : Mem ℕ}
open Gauge Wedge.Spin.Crop Phys.Uncut Phys.Uncut.Timeline.Track
variable {issuer : Issuer F} {δ : ℝ} {solver : Sparse.Input F → Sparse.Stage F}
  {result : Sparse.Stage F}
variable {D : Data F}

open NR15.Small.Screen.Dual.Forecast.Sprint
open NR15.Radius
set_option maxHeartbeats 900000


theorem charge_change {W H : ℕ} (u : D.cols j ≤ W) (v : D.height j ≤ H)
    (e : j ∈ D.active) :
    D.boundFee j ≤ 60000000 * Observed.rate W H * D.demand j := by
  have t : (↑(min (D.demand j) (D.height j)):ℝ)+1 ≤ 2*(D.demand j:ℝ) := by
    have := Data.demand_pos e
    exact_mod_cast (show min (D.demand j) (D.height j) + 1 ≤ 2*D.demand j by omega)
  have c : Observed.rate (D.cols j) (D.height j) ≤ Observed.rate W H := by
    unfold Observed.rate;gcongr;exact logFactor_mono u
  unfold Data.boundFee money
  calc
    _ ≤ 3*(10000000 * Observed.rate W H * (2*(D.demand j:ℝ))) := by
      have h := zero_le_one.trans (rate_pos W H)
      gcongr
    _ = _ := by ring

def overhead (n H : ℕ) := 30000000*((H:ℝ)+1)^3*((logFactor n:ℝ)+1)^2

theorem charge_height {H : ℕ} (D : Data F) (j : ℕ) (v : D.height j ≤ H) :
    D.boundFee j ≤ overhead D.width H * ((D.cols j:ℝ)+1) := by
  unfold Data.boundFee money Observed.rate
  calc
    _ ≤ 3*(10000000 * (((D.cols j:ℝ)+1)*((H:ℝ)+1)^2*((logFactor D.width:ℝ)+1)^2)
        * ((H:ℝ)+1)) := by
      gcongr
      · exact logFactor_mono (D.column_bound j)
      exact (min_le_right _ _).trans v
    _ = _ := by unfold overhead;ring

theorem total_changed {W H k : ℕ}
    (u : ∀ j ∈ D.active, D.cols j ≤ W) (v : ∀ j ∈ D.active, D.height j ≤ H)
    (b : ∑ j ∈ D.active, D.demand j ≤ 2*k) :
    ∑ j ∈ D.active, D.boundFee j ≤ 120000000*Observed.rate W H*k := by
  refine (sum_le_sum (fun j z => charge_change (u j z) (v j z) z)).trans ?_
  rw [← Finset.mul_sum,← Nat.cast_sum]
  have c := (Nat.cast_le (α:=ℝ)).mpr b
  rw [Nat.cast_mul, Nat.cast_ofNat] at c
  exact (mul_le_mul_of_nonneg_left c (mul_nonneg (show (0:ℝ) ≤ 60000000 by norm_num)
    (zero_le_one.trans (rate_pos W H)))).trans_eq (by ring)

theorem Ready.total_height (s : Ready D) {H : ℕ} (v : ∀ j ∈ D.active, D.height j ≤ H) :
    ∑ j ∈ D.active, D.boundFee j ≤
      60000000*((D.width:ℝ)+1)*((H:ℝ)+1)^3*((logFactor D.width:ℝ)+1)^2 := by
  have z : D.active ⊆ D.used := filter_subset _ _
  have w := (sum_le_sum_of_subset_of_nonneg z
    (fun j _ _ => show 0 ≤ (D.cols j:ℝ)+1 by positivity)).trans s.sums.1
  refine (sum_le_sum (fun j z => charge_height D j (v j z))).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left w (show 0 ≤ overhead D.width H from
    by unfold overhead; positivity)).trans_eq (by unfold overhead;ring)

end NR53.Repair.Actual.Forest.Review
