import NR15.Tier.DrStorm
import NR15.Ride.Launch
import NR15.Split.Settled
import NR15.Tier.DtStorm
import NR15.Flag.ShuttleKey
import NR15.Flag.CommonClock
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


def ask (t : Stage F) (b : Port.Book F) : NR53.Forest.Request :=
  NR53.Forest.request t.rows t.pairs (Ride.rates t b) (Ride.tree t b) b.1.2

def desk (h : Pitch) (n : ℕ) (t : Stage F) (y : Bunch F) (b : Port.Book F) :=
  prepared_job h.rows h.N h.H h.a h.b (h.width 1)
    (rinse n t.pairs y.1.2.2.1 y.1.1) y.1.2.2 (ask t b)

def mix (h : Pitch) (n : ℕ) (t : Stage F) (y : Bunch F) (b : Port.Book F) (m : ℕ) :=
  let w := train n h.rows h.N h.H h.a h.b (h.width 1) (h.width 1)
    (rinse n t.pairs y.1.2.2.1 y.1.1) y.1.2.2 (ask t b) m
  Chart.adjusted t.pairs y.1.2.2.1 b.1.1 w.2.2 b.2.2.2

def track (h : Pitch) (n : ℕ) (t : Stage F) (y : Bunch F) (b : Port.Book F) (m : ℕ) :=
  shiftBy n h.rows t.pairs h.N h.H h.a h.b (h.width 1) (h.width 1)
    y.1.1 y.1.2.2 (ask t b) m

abbrev Output (F : Type) := Bunch F × Port.Book F × ℕ

def run (h : Pitch) (n : ℕ) (t : Stage F) (y : Bunch F) (b : Port.Book F) (m : ℕ) : Output F :=
  let z := track h n t y b m
  (((z.2,y.1.2),y.2),(b.1,z.1.1.2.2,b.2.2.1,mix h n t y b m),z.1.1.1)

def Ready (h : Pitch) (n : ℕ) (t : Stage F) (y : Bunch F) (b : Port.Book F) (m : ℕ) : Prop :=
  Pivot.Filed y.1.1 h.N h.H h.a h.b (h.width 1) ∧
  Leaves n h.rows t.pairs h.N h.H h.a h.b (h.width 1) (h.width 1)
    (h.depth 1) y.1.1 y.1.2.2 (ask t b) m

structure Conditions (h : Pitch) (n : ℕ) (t : Stage F) (b : Port.Book F) (m : ℕ) : Prop where
  valid : h.Valid
  level : 1 ≤ h.d
  pos : 0 < m
  slice : 8*m ≤ h.slice
  space : 2*(h.width 1*h.width 1) ≤ h.H
  scale : Rail.Scale n h.rows t.pairs h.N h.H (h.width 1) h.b (h.depth 1) (2*m)
  cap : Capacity n h.rows h.N h.H h.a h.b (h.width 1) (h.depth 1+(5*(2*m)+4))
  narrow : Rail.Narrow t.rows h.H (Ride.tree t b)

end NR15.Stairs.Common

