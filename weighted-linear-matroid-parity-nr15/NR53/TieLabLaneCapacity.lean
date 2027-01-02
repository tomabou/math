import NR53.TieLabLaneLanding
import NR53.WideLabCarry

/-! Bound the actual archive and grid of the stationary exchange. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {u N M k : ℕ} {δ P R C : ℝ}
open Ordinary Recovery.Extract Renew
open Phys.Uncut
variable {B : Board F} {d : Reader F}
variable (y : Trip F)

section
open Front Front.Archive

theorem Trip.width_le : width y.before ≤ y.N := by
  have := y.source_room.span
  omega

theorem Trip.height_le : height y.before ≤ y.u^12 := by
  have z : 14*height y.before+5 ≤ y.u^12 := y.source_room.row
  omega

theorem Trip.held : Branched.branches y.board ≤ 10*y.N :=
  (Restart.resumed_branches y.frame).trans
    ((y.source.full.tenfold y.source.ordered).trans (Nat.mul_le_mul_left _ y.width_le))

theorem Trip.empty (i : ℕ) : ClearTail (y.board.2 i) :=
  Rounds.Sweep.vacant_after y.frame i

theorem Trip.shallow (i : ℕ) : (y.board.2 i).2.1 ≤ y.N := by
  have l := (file_towers (Restart.rejoin (Restart.along y.frame)).1 i).2
  refine (l.trans (Restart.resumed_count y.frame)).trans
    ((y.source.full.tenfold y.source.ordered).trans ?_)
  have z := y.source_room.span
  change 10*width y.before ≤ y.N
  omega

theorem Trip.stored : Window.Stored y.board (Restart.grid y.frame) :=
  Restart.resumed_grid y.source.full y.source.ordered (Feed.same_mask y.setting y.before)
    (.refl y.source.valid.basis)

theorem Trip.preference : ∀ t, Window.Preferred y.board (Restart.rank y.frame) t :=
  Restart.resumed_order y.source.full y.source.ordered (Feed.same_mask y.setting y.before)
    (.refl y.source.valid.basis)

end

/-! The moved piles satisfy the required depth and ticket estimates. -/
theorem Trip.depth : Feed.DepthFit y.first y.N := by
  obtain ⟨_,_,g⟩ := y.geometry
  have p := Branched.prepared (a:=y.charged) g.region y.live y.full.ready y.feasible g.choices
  have s : Restart.Short y.board (Rounds.increment y.N) :=
    fun i _ => (y.shallow i).trans (Nat.le_add_left _ _)
  have q : Restart.Short y.first.2.1.1 (2*Rounds.increment y.N) := by
    rw [two_mul]
    exact Rounds.step_short p s y.distance (y.limits.2.trans y.width_le)
  have l : 2 ≤ y.N := le_trans (by decide : 2 ≤ 165) y.room
  exact (logFactor_mono (Nat.le_succ _)).trans
    (Rounds.depth_log q (y.first_bounds.2.trans y.width_le) l le_rfl)

theorem Trip.funds :
    Phys.Reader.Collect.funds y.first.2.1.1.1.1.1.1.1 (unroll y.first.2.1.1) ≤ 19*y.N := by
  obtain ⟨_,_,g⟩ := y.geometry
  have p := Branched.prepared (a:=y.charged) g.region y.live y.full.ready y.feasible g.choices
  have q := Rounds.compressed_move p y.distance (y.limits.2.trans y.width_le)
  rw [Rounds.prepared_count] at q
  refine (Phys.Reader.Collect.funds_runs _ _).trans (q.trans ?_)
  exact (Nat.add_le_add_right y.held (9*y.N)).trans_eq (by ring)

theorem Trip.light : Light y.first y.N := by
  have g : runsReady y.first.2.1.1 := y.landed.full.reader_ready y.landed.sums
  unfold Light
  rw [ticket_value g]
  exact (min_le_right _ _).trans
    ((Nat.mul_le_mul y.funds y.depth).trans_eq (by ring))

/-! A stationary compression at the destination prepares both the next scan and its sparse directory. -/
def Trip.target := Feed.refreshed y.setting y.first
def Trip.stub := Feed.frame y.setting y.first
def Trip.slot := Feed.firstMap y.setting y.first

theorem Trip.shelf :
    Feed.Shelf y.target.2 y.u y.N y.slot :=
  Feed.from_current y.landed y.first_room y.light y.depth le_rfl y.room

theorem Trip.accepted :
    InView (Feed.survey F) (small y.setting y.target) y.target y.N
      y.x.1.matrix y.costs y.interim :=
  Feed.reenter y.landed y.first_room

theorem labels_keep {a : Settings} {s : State F} (z : Guard.Labels a s) :
    Guard.Labels (small a s) s := z

theorem oriented_keep {p : ℕ} {J : Selection p} {v : Addr} {x : Tableau F}
    (z : Depot F) (o : Restart.Oriented J v x) :
    Restart.Oriented J v (Window.basePrice z x) := fun i => o i

theorem Trip.first_labels : Guard.Labels y.setting y.first :=
  oriented_keep (Window.destination y.issue) y.oriented

theorem Trip.labels :
    Guard.Labels (small y.setting y.target) y.target :=
  labels_keep (a:=y.setting) (s:=y.target) (y.first_labels.stationary y.landed)

theorem Trip.printer (e : 0 < δ) :
    Guard.Print δ y.stub y.N (Guard.basic δ y.u y.N (y.u^15)) :=
  Guard.printed (Feed.at_start y.landed y.first_room y.light y.depth)
    (Feed.same_mask y.setting y.first) (.refl y.landed.valid.basis) e le_rfl y.room

end NR53.Branched.Rescan.Outer
