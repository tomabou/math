import NR53.LapwingThawReady
import NR53.InitLabPeriodStrideStock

/-! One bound for the input snapshot, scoped lookup and recovery. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period.Shipment
open Finset Matrix Skew Skew.Hubs Wedge Wedge.Recover
open Phys Phys.Reader Phys.Bands.Level Tables Front Ordinary Packing
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {a : Settings} {z : State F}
  {d k N : ℕ} {δ : ℝ}
  {A : Mat F a.1.1 a.1.2} {w : Fin a.1.2 → ℤ} {L : Prices a.1.1 d}
  {τ : Reprice.Task (Ordinary.Name a.1.2 (live a z)) (width z)}
  {C : Matrix (Fin (width z)) (Fin (width z)) F} {s : Fin (width z) → ℤ}
  {T : Fin (width z) → Fin (width z) → F} {board : Flip.Board F}
  {U G : Type} [Fintype U] {D : Family F (Fin (width z)) U}
  {R : Hubs D G} {P : G → FamilyOut F (Fin (width z))}
  {g : Fin (width z) → Prop} {μ : Fin (width z) → Fin (width z)}
  {ι : ↥(live a z) → Fin (width z)} {machine : Stock.Engine F k δ}
open Wedge.Spin Spin.Deferred Spin.Deferred.Ledger
open NR53.Branched.UpperFile
open Recovery.Extract Substitute.Pool

open NR53.Branched.Rescan.Period.Bound Restitch
open Projection

variable {K N₀ : ℕ} {slots : Slim.Start F}

variable {I : Type*} {a₀ : I → Settings} {z₀ : I → State F} {s₀ : I → Slim.Start F}
  {N₁ : I → ℕ} {v₀ : I → Ledger.Log F} {y₀ : I → Reentry F}
  {v : Ledger.Log F} {y : Reentry F} {T₀ : I → ℝ} {Q₀ : I → ℕ}
open Hidden Blocks
variable {solver : Code F (Blocks.Task F) IDs} {c₁ : ℕ}

def fare (δ : ℝ) (u N : ℕ) :=
  openPrice δ u N * (1+17*(logFactor N:ℝ))

theorem initial_le (δ : ℝ) (a : Settings) (N : ℕ) :
    entryCost δ a N ≤ entryFee δ a.2.1.1 N 15 := by
  have l : (logFactor N:ℝ)^2 ≤ (logFactor (200*N):ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (logFactor_mono (by omega))) _
  unfold entryCost NR53.Interval.rate Ordinary.Route.multiplier entryFee
  rw [Nat.cast_pow]
  exact le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left l (by positivity)) (by positivity)) (by apply le_of_eq; ring)

theorem small_fare (u N : ℕ) (δ : ℝ) :
    openPrice δ u N ≤ fare δ u N :=
  le_mul_of_one_le_right (by unfold openPrice entryFee; positivity)
    (le_add_of_nonneg_right (by positivity))

theorem cheap (δ : ℝ) (a : Settings) (N : ℕ) :
    entryCost δ a N ≤ fare δ a.2.1.1 N :=
  (initial_le δ a N).trans ((le_mul_of_one_le_left (by unfold entryFee; positivity)
    (show (1:ℝ) ≤ 1000000002 by norm_num)).trans (small_fare ..))

end NR53.Branched.Rescan.Period.Shipment
