import NR15.Boat.Change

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

open NR15.Root.High.Logbook NR15.Boat
open NR53.Repair.Actual.Forest
variable {a : Return δ k x} {key : Mem ℕ} {fare : ℕ}

open NR53.Branched.Refill NR53.Repair NR53.Skew Matrix
open NR53.Branched.Rescan.Period NR53.Phys.Uncut NR15.Flag
namespace Return
variable (a : Return δ k x)


abbrev real (x : Attempt F c) (q : Run x) := Set.range (Branched.layout q.z.τ).leg
abbrev keepers := real x a.q
abbrev mix := (Review.hot_output (hot F) a.q.group.run).2.2
abbrev blank := a.pack.2.2

theorem turns : BasisMove (Branched.layout a.q.z.τ) a.shift := by
  have e := a.r.receipt
  obtain ⟨K,M,w,b,_⟩ := e.table
  obtain ⟨α,m⟩ := detach (congrArg Prod.fst e.width) e.typed w e.separate e.leaf e.aligned_colors b
  exact strip_move m

theorem first_move : Courier.Status a.q.G (fun _ => 0) a.keepers (rank₁ x) a.mix :=
  Boat.status a.q.trip.floor.update.move.unit
    (Shoal.color_block a.q.trip.file a.q.trip.floor.update.move)
    (paired a.q.trip.floor.update.move) a.q.trip.floor.lines (fun _ _ => rfl)

theorem composed :
    readable (wide₁ x) a.board.1 =
      Repair.transport a.shift (Repair.transport a.q.G (readable (wide₁ x) (matrix x))) := by
  obtain ⟨_,_,j⟩ := a.q.trip.job.ready
  obtain ⟨_,_,_,_,_,v,_⟩ :=
    Shoal.view j a.q.trip.floor.target.place a.r.good a.r.fit a.q.trip.job.exterior
  exact (stripped a.r.receipt).1.trans (congrArg (Repair.transport a.shift) v)

end Return
end NR15.Bay
