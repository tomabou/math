import NR15.Flag.FlowQuota
import NR15.Flag.CommonToday
import NR15.Flag.CommonPaced
import NR15.Ride.Done
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
noncomputable section
namespace NR15.Stairs.Concourse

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


open NR15.Tune NR15.Terrain NR15.Ride NR15.Anchor NR15.Mid
open NR15.Tier.Study (radius span)
variable {a : Design} {w d i v : ℕ}

def ramp (h : Pitch) (t : Stage F) (n i : ℕ) (y : Bunch F) :=
  Lift.down h (i+1) n t.pairs t.rows y i

def step (h : Pitch) (t : Stage F) (n i : ℕ) (y : Bunch F) (b : Port.Book F) (v : ℕ) :=
  Common.run h n t (ramp h t n i y) b (Tail.cap (radius t) v)

def next (h : Pitch) (t : Stage F) (n : ℕ) (z : Common.Output F) : Bunch F × Port.Book F :=
  (Lift.down h 1 n t.pairs t.rows z.1 1,z.2.1)

def follow (a : Design) (t : Stage F) (w n d i : ℕ) (y : Bunch F) (b : Port.Book F) (v : ℕ) :=
  let h := pitch a t w d
  next h t n (step h t n i y b v)

structure Clearance (h : Pitch) (t : Stage F) (n i : ℕ) (y : Bunch F) (b : Port.Book F) (v : ℕ) : Prop where
  slope : Lift.Prepared h (i+1) n t.pairs t.rows y i
  size : Common.Conditions h n t b (Tail.cap (radius t) v)
  gate : Common.Ready h n t (ramp h t n i y) b (Tail.cap (radius t) v)
  last : Lift.Prepared h 1 n t.pairs t.rows (step h t n i y b v).1 1

structure Permitted (a : Design) (t : Stage F) (w n d i : ℕ) (y : Bunch F) (b : Port.Book F) (v : ℕ) : Prop where
  floor : Floor a t w n d
  above : i < a.d
  clear : Clearance (pitch a t w d) t n i y b v

variable [NeZero n] {task : Reprice.Task (Ordinary.Name t.pairs S₀) n}

theorem descend (seat : Seat t h (i+1) clocks task y b K)
    (steps : ∀ j, j < i+1 → Lift.Step n h j) (fresh : Fresh h.P h.d clocks)
    (left : S₀.Nonempty) (small : y.2.2 (i+1) ≤ h.H*h.H/4) :
    Lift.Prepared h (i+1) n t.pairs t.rows y i ∧
    Seat t h 1 clocks task (ramp h t n i y) b K ∧
    (ramp h t n i y).2.2 1 ≤ h.H*h.H/4 := by
  obtain ⟨q,u⟩ := Lift.balance_down seat steps fresh left small (Nat.le_succ _)
  rw [Nat.add_sub_cancel_left] at u
  refine ⟨q,u,?_⟩
  by_cases z : i = 0
  · subst i;exact small
  have e := Lift.down_age (h:=h) (i:=i+1) (p:=t.pairs) (r:=t.rows) (n:=n) (y:=y) z
  rw [Nat.add_sub_cancel_left] at e
  exact e.trans_le (Nat.zero_le _)

end NR15.Stairs.Concourse

