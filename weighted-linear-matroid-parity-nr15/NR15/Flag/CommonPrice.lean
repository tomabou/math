import NR15.Flag.CommonReturn
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
noncomputable section
namespace NR15.Stairs.Common

open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Phys
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR15.Root NR15.Root.Mid NR15.Root.Pivot NR15.Root.Cargo
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset Matrix Module Skew
open scoped Classical symmDiff
open NR15.Root.Solo NR15.Root.Solo.Relaunch NR53.Branched.Rescan.Period
open NR15.Flag NR15.Flag.Macro NR15.Flag.Macro.Migrate NR15.Digit
open NR15.Tenure NR15.Payments NR15.Flag.Lobby

open NR53.Forest NR53.Phase NR15.Flag.StaticCost NR15.Run
open NR53.Snapshot NR53.Substitute.Pool NR15.Boundary
variable {F : Type} [Field F] [DecidableEq F] {n k m j : ℕ}
  {h : Pitch} {t : Stage F} {b : Port.Book F} {y : Bunch F}
  {J K : Selection t.pairs} {S₀ : Selection t.rows}
  {G : Locations t.rows (Ride.tree t b).1 (NR53.Forest.count (Ride.tree t b)+1)}
  {φ : Fin (NR53.Forest.count (Ride.tree t b)+1) → ℕ} 
  {clocks : Mem ℕ} {ι : Type*} {δ : ℝ}


def price (δ : ℝ) (h : Pitch) (B : ℕ) :=
  envelope δ h.N h.H (h.width 1+h.width 1) B 0

def fare (h : Pitch) (n : ℕ) (t : Stage F) (y : Bunch F) (b : Port.Book F) (m : ℕ) :=
  ticket n h.rows t.pairs h.N h.H h.a h.b (h.width 1) (h.width 1) y.1.1 y.1.2.2 (ask t b) m

theorem Conditions.n_le (r : Conditions h n t b m) : n ≤ h.N :=
  (Nat.le_mul_of_pos_left _ (by decide : 0 < 10)).trans r.cap.width

theorem Conditions.p_le (r : Conditions h n t b m) : t.pairs ≤ h.N :=
  r.scale.names.trans r.n_le

theorem Conditions.soap (r : Conditions h n t b m) (dt : 0 < δ) (B : ℕ) :
    Relaunch.soap h.N h.H ≤ price δ h B := by
  have s := from_rail r.scale
  exact (soap_bound (b₀:=B) (k:=0) s dt).trans
    (envelope_mono dt (Nat.le_add_right _ _) le_rfl le_rfl)

theorem Conditions.budget (r : Conditions h n t b m) (dt : 0 < δ) (B : ℕ) :
    Pivot.budget δ h.N h.H (h.width 1) ≤ price δ h B := by
  have s := from_rail r.scale
  exact ((s.bounds (k:=0) (Q:=0) dt).budget.trans (s.envelope_base (B:=B) (k:=0) dt)).trans
    (envelope_mono dt (Nat.le_add_right _ _) le_rfl le_rfl)

theorem Conditions.train (r : Conditions h n t b m) (dt : 0 < δ) (B : ℕ) :
    Rail.total δ h.N h.H (h.width 1) ≤ price δ h B :=
  rail_ticket (from_rail r.scale) dt

theorem Conditions.pairs (r : Conditions h n t b m) (dt : 0 < δ) (B : ℕ) :
    (t.pairs:ℝ) ≤ price δ h B :=
  (Nat.cast_le.mpr r.p_le).trans (soap_small.trans (r.soap dt B))

end NR15.Stairs.Common

