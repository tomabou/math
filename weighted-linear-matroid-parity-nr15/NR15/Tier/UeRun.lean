import NR15.Tier.UeBounds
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


theorem service (issuer : Issuer F) (g : HotSolves solver) :
    ComponentPaced solver Data.Gentle Data.boundFee := by
  intro I a l h
  have v (i) := (h i).1.1.local_bounds (h i).1.2 (l i)
  choose t u b using fun i =>
    ((h i).1.1.hot_trace (h i).1.2 issuer g).1 (v i).2.1
  let e := fun i => min (speed (a i).input (a i).cols) (2*(a i).height+2)
  have d (i) : t i ≤ hours (a i).height (e i) := by
    unfold hours e
    rw [min_assoc,min_self]
    exact b i
  apply ((Cursor.base_gather (fun i => (h i).1)).mono
    (fun i => Cursor.base_le Data.boundFee_nonneg (a i))).seq
  refine ((paced_tour (fun i => (a i).input) u d (fun i => (v i).1)).mono
    (fun i => (Data.hot_le (v i).2.2).trans (Data.fee_le (h i).mem))).cap ?_
  intro i
  apply logFactor_mono
  exact ((a i).1.column_bound _).trans (show (a i).width ≤ allot (a i).width from
    by unfold allot;omega)

end NR53.Repair.Actual.Forest.Review
