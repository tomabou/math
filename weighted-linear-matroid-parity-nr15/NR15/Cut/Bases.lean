import NR15.Root.HiAfter
import NR15.Cut.Paid
import NR15.Survey.Paid
import NR15.Sounding.Post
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

open NR15.Root.High.Logbook NR15.Cut
open NR53.Repair.Actual.Forest
variable {a : Return δ k x} {key : Mem ℕ} {fare : ℕ}


abbrev rate₁ (x : Attempt F c) := Shoal.extra (t₁ x).pairs (axis x) (alloc x)

theorem Run.before (q : Run x) :
    Hull.Given (wide₁ x) (rank₁ x) (fund x) (Run.panel x) (rate₁ x)
      q.out.2.1 q.out.2.2.1 q.out.2.2.2 q.z.hit (mask x) := by
  have r := (room x).wide
  exact q.trip.new_given (printer F) (hot_solves F)
    (show 10*wide₁ x ≤ fund x from by omega)
    (Run.size x).1 le_rfl (Run.size x).2

theorem Return.later (a : Return δ k x) :
    Hull.Given (wide₁ x) (rank₁ x) (fund x) (block x) (rate₁ x)
      a.board.2.1 a.board.2.2.1 a.board.2.2.2 a.q.z.hit (mask x) :=
  a.q.trip.post a.r rfl ((high_pos _).trans (high_le _)) (room x)

theorem refresh (n : ℕ) [NeZero n] (z : Cabinet F) (D : Tableau F) (φ : Set (Fin n) → ℕ) (i : Fin n) :
    massAt φ (pressed n z D).2.1 i = massAt φ (prior n z D).2 i := by
  let w := stageJob n (prior n z D).1 (prior n z D).2
  have e : Outline n (prior n z D).2 w.refreshed :=
    Outline.trans (g:=w.1) ⟨rfl,fun _ _ => rfl,fun _ _ => rfl⟩ (Outline.job w)
  exact e.mass

theorem Return.depth_bound (a : Return δ k x) (i : Fin (wide₁ x)) :
    massAt (Meter.mark (scale₁ x)) a.board.2.1 i ≤ limit x := by
  obtain ⟨u,v⟩ := collect_ready (Bar.received a.r.receipt a.r.file.reader)
  have e := decline (φ:=Meter.mark (scale₁ x)) (i:=i) (stripped a.r.receipt).2
  exact (refresh (wide₁ x) a.b.state a.table _ i).trans_le <| e.trans ((u.mass (φ:=Meter.mark (scale₁ x)) v i).trans_le (a.r.tall i))


end NR15.Bay
