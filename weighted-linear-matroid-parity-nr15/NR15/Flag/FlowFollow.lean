import NR15.Flag.FlowWalk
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

theorem landed (p : Pass t b K G φ m₀ (z₀).2.2 (z₀).2.1.2.1) :
    Well t (z₁).2 K ∧ (Port.view t (z₁).2).chosen = (Port.view t b).chosen ∧
    ∃ k j, Tail.Shift A t.charge (U) (shadow t (z₁).2 K) k j ∧
      (Idle t (shadow t (z₁).2 K) →
        (shadow t (z₁).2 K).vertices < (U).vertices ∨ m₀ ≤ k) :=
  ⟨⟨p.well.prepared,p.well.simple⟩,rfl,_,_,p.shift,p.blocked⟩

theorem followed (floor : Floor a t w n d) (left : S₀.Nonempty)
    (above : i < a.d) (lo : v ≤ w) (hi : w ≤ 2*v)
    (well : Well t b K) (seat : Seat t (h₀) (i+1) clocks task y b K)
    (idle : Idle t (U)) (ordinary : special t b = false)
    (fr : Fresh (a.P (radius t)) a.d clocks)
    (fr₁ : Fresh (a.P (radius t)) a.d (revise a.d 0 1 clocks))
    (small : y.2.2 (i+1) ≤ (h₀).H*(h₀).H/4) :
    let out := follow a t w n d i y b v
    Permitted a t w n d i y b v ∧
    Seat t (h₀) 0 (revise a.d 0 1 clocks) task out.1 out.2 K ∧
    Stack.Flow a.d y.2.2 out.1.2.2 0 0 ∧
    Well t out.2 K ∧ (Port.view t out.2).chosen = (Port.view t b).chosen ∧
    ∃ k j, Tail.Shift A t.charge (U) (shadow t out.2 K) k j ∧
      (Idle t (shadow t out.2 K) →
        (shadow t out.2 K).vertices < (U).vertices ∨ m₀ ≤ k) := by
  obtain ⟨G,φ,sites⟩ := well.sites idle
  have le := Nat.succ_le_succ above.le
  obtain ⟨c,s,p⟩ := run_steps (floor.common_today lo hi b)
    seat (floor.steps le) fr fr₁ left small sites ordinary
  exact ⟨⟨floor,above,c⟩,s,pushed (h:=h₀) (t:=t) (n:=n) (v:=v) (b:=b) le,
    landed (h:=h₀) (n:=n) (i:=i) (y:=y) p⟩

end NR15.Stairs.Concourse

