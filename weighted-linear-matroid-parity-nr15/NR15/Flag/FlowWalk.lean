import NR15.Flag.FlowRamp
import NR15.Flag.CommonUpdate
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

variable [NeZero n] {task : Reprice.Task (Ordinary.Name t.pairs S₀) n}
local notation "h₀" => pitch a t w d
local notation "m₀" => Tail.cap (radius t) v
local notation "z₀" => step h t n i y b v
local notation "z₁" => next h t n (step h t n i y b v)
local notation "z₂" => follow a t w n d i y b v
local notation "U" => shadow t b K
local notation "A" => t.array.matrix

theorem move (q : Common.Conditions h n t b m)
    (seat : Seat t h 1 clocks task y b K)
    (fr : Fresh h.P h.d clocks)
    (sites : Sites t b K G φ) (o : special t b = false) :
    let z := Common.run h n t y b m
    Common.Ready h n t y b m ∧ Pass t b K G φ m z.2.2 z.2.1.2.1 ∧
      Seat t h 1 (revise h.d 0 1 clocks) task z.1 z.2.1 K := by
  obtain ⟨r,p,u⟩ := Common.update q fr sites o (J:=(Port.view t b).chosen) rfl seat
  exact ⟨r,p,u⟩

theorem run_steps
    (q : Common.Conditions h n t b m₀)
    (seat : Seat t h (i+1) clocks task y b K)
    (steps : ∀ j, j < i+1 → Lift.Step n h j)
    (fr : Fresh h.P h.d clocks) (fr₁ : Fresh h.P h.d (revise h.d 0 1 clocks))
    (left : S₀.Nonempty) (small : y.2.2 (i+1) ≤ h.H*h.H/4)
    (sites : Sites t b K G φ) (o : special t b = false) :
    Clearance h t n i y b v ∧
    Seat t h 0 (revise h.d 0 1 clocks) task (z₁).1 (z₁).2 K ∧
    Pass t b K G φ m₀ (z₀).2.2 (z₀).2.1.2.1 := by
  obtain ⟨p,s,k⟩ := descend seat steps fr left small
  obtain ⟨r,g,u⟩ := move q s fr sites o
  obtain ⟨l,x⟩ := Lift.balance_down u (fun j hj => steps j (by omega)) fr₁ left k (le_refl _)
  exact ⟨⟨p,q,r,l⟩,x,g⟩

theorem pushed (l : i+1 ≤ h.d+1) :
    Stack.Flow h.d y.2.2 (z₁).1.2.2 0 0 := by
  have g := Lift.down_flow (h:=h) (y:=y) (n:=n) (p:=t.pairs) (r:=t.rows) l (Nat.le_succ i)
  have f := Lift.down_flow (h:=h) (y:=(z₀).1) (n:=n) (p:=t.pairs) (r:=t.rows)
    (show 1 ≤ h.d+1 by omega) (le_refl _)
  exact g.seq f

end NR15.Stairs.Concourse

