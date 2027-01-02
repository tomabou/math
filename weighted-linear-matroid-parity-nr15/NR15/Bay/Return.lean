import NR15.Bay.Permit
import NR15.Regrade.Simulate
import NR15.Snow.Statement
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bay

open NR53 NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart
open NR53.Substitute.Pool NR15.Flag NR15.Tier NR15.Tier.Market NR15.Cedar Finset
open NR15.Root.High NR15.Flag.Aux.Epoch
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Digit.Stage F} {s y : Digit.Frame F} {u : Ordinary.Answer}
  {b m n h k N M D G H Q g j c : ℕ} {o : Root.Output} {grid : Grid F}
open NR15.Pier NR15.Pier.Item NR15.Root.High.Glide
open NR53.Phys.Reader NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR53.Branched.Rescan.Renew NR53.Wedge NR53.Phase
variable {x : Attempt F c}

open NR53.Repair.Actual.Forest NR15.Flag.Aux

namespace Run
variable (q : Run x)
abbrev base := Snow.loaded (wide₁ x) (rank₁ x) (labels x) q.out q.whole.2.1 q.whole.2.2
abbrev fee := Deposit.cost q.z.source (wide (t₁ x)) (gate (t₁ x) (turn₁ x))
    (Shoal.extra (t₁ x).pairs (axis x) (alloc x))
end Run

structure Return (δ : ℝ) (rate : ℕ) (x : Attempt F c) where
  q : Run x
  b : Bank.New F (wide₁ x)
  z : Chain.Desk F
  T : ℝ
  r : Regrade.Result q.z.τ (t₁ x).array.matrix (t₁ x).charge (cash x).dual (reply x)
      (poi x) (rank₁ x) (axis x) (alloc x) (labels x) (field x) (matrix x) q.z.K
      (scale₁ x) (limit x) q.len q.group (hot F) q.ν q.G b
  skin : Frost.Snapshot b.state z.1
  twin : Handoff.Twin (rank₁ x) (wide₁ x) (Bank.surface q.entry b) z.2.1
  rows : Mouth.Lists z.2.2 (wide₁ x) (limit x) b.rows
  bill : Flake.rebuild δ ((q.book,q.k),q.base) z T
  time : Regrade.Duration (scale₁ x) (field x) b.state (Epoch.unit δ rate (size (t₁ x))) T q.fee (wide₁ x)

namespace Return
variable (a : Return δ k x)
abbrev table := Regrade.restored a.q.group (hot F) a.b
abbrev board := pressed (wide₁ x) a.b.state a.table

theorem read : Bar.PaidRead (wide₁ x) (rank₁ x) (fund x) (block x) (2*a.q.len) a.b.state a.table :=
  a.q.trip.reread rfl ((high_pos _).trans (high_le _)) (room x)
    ((wide_total _).trans (buffer_N _)) (Pier.within (t:=t₁ x) (saved x)) (Pier.cover _ _) a.r
end Return

end NR15.Bay
