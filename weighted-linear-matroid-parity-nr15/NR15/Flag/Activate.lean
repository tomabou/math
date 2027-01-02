import NR15.Flag.GangStrong
import NR15.Flag.ShuttleFloor
import NR15.Anchor.Seat
import NR15.Split.Balance
import NR15.Ages.Wallet
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
noncomputable section
namespace NR15.Stairs.Gangway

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
variable {F : Type} [Field F] [DecidableEq F] {n p k r i m j j₀ : ℕ}
  {h : Pitch} {N H a b M : ℕ} {t : Stage F} {X : t.Snapshot} {S₀ : Selection t.rows}
  {L : Port.Book F} {u : Port.Data F} {E clocks : Mem ℕ} {deck : Deck F}
  {ι : Type*} {δ : ℝ} {T : ι → ℝ} {y : Bunch F}


open NR15.Terrain NR15.Tune NR15.Ages NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (radius span)
variable {a : Design} {w d : ℕ}


def startAt (a : Design) (t : Stage F) (w : ℕ) (u : Port.Data F) :=
  beginAt u.1.2.2.1.width t.rows (a.N (radius t) (span t)) (a.H (radius t)) (a.a (radius t) w) u

def enter (a : Design) (t : Stage F) (w : ℕ) (u : Port.Data F) : ℕ × Bunch F :=
  let z := startAt a t w u
  let h := pitch a t w z.1
  (z.1,Lift.down h (a.d+1) u.1.2.2.1.width t.pairs t.rows z.2 (a.d+1))

structure Enabled (a : Design) (t : Stage F) (w : ℕ) (u : Port.Data F) : Prop where
  clear : Clearance u.1.2.2.1.width t.rows (a.N (radius t) (span t)) (a.H (radius t)) (a.a (radius t) w) u
  floor : Floor a t w u.1.2.2.1.width (startAt a t w u).1
  ready : Lift.Prepared (pitch a t w (startAt a t w u).1) (a.d+1)
    u.1.2.2.1.width t.pairs t.rows (startAt a t w u).2 (a.d+1)

theorem down_empty (z : y.2.2 = Stack.empty) :
    (Lift.down h i n p r y j).2.2 = Stack.empty := by
  induction j with
  | zero => exact z
  | succ j ih =>
    change Stack.push (Lift.down h i n p r y j).2.2 (i-(j+1)) = Stack.empty
    rw [ih]
    funext k
    by_cases e : k = i-(j+1)
    · subst k;exact Stack.push_here _ _
    exact Stack.push_else _ e

theorem fresh_enter (a : Design) (t : Stage F) (w : ℕ) (u : Port.Data F) :
    (enter a t w u).2.2.2 = Stack.empty :=
  down_empty rfl

theorem admit (v : Port.Ready t X S₀ u) :
    NeZero u.1.2.2.1.width ∧ u.1.2.2.1.width = 2*(t.pairs+S₀.card) ∧ X.live ⊆ S₀ := by
  obtain ⟨n₀,h,e,c,r,ρ,π,τ,s,Q,A₀,A,p,g⟩ := v
  rw [p.shelf.width]
  exact ⟨h,p.width,p.seats.sub⟩

end NR15.Stairs.Gangway

