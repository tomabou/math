import NR15.Tier.StudyLaunch
import NR15.Tier.StudyScaleRun
import NR15.Flag.ArbitrarySource

/-! The stationary reconstruction has supplied the full matrix,
the time-independent list of opening priorities, and the frozen
stack directory for the arbitrary-source algorithm. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Skew NR53.Front Finset Classical
open NR53.Branched NR15.Digit NR53.Phase NR53.Wedge NR53.Skew.Hubs
open NR53.Phys.Uncut NR53.Front.Archive
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F}

def updateRow (v : RankedGrid F) (y : Mem F) (n : ℕ) : RankedGrid F :=
  (store v.1 0 (tab 0 (n+1) (fun i => y (i-1))),v.2)
def values (t : Stage F) (x : Digit.Frame F) (a : Mem F) :=
  updateRow (ranked t x) (signal t (reset t x) a) (Digit.width (reset t x))
abbrev z (t : Stage F) (x : Digit.Frame F) (a : Mem F) := clock t (reset t x) a
abbrev size (t : Stage F) (x : Digit.Frame F) := Digit.width (reset t x)

namespace Witness
variable (b : Witness t (reset t x)) (a : Mem F)
include b

theorem prepared (g : Completed t x) (m : b.One a) :
    Uncut.Extra.Prepared (size t x) (z t x a) (values t x a) := by
  have l : size t x = b.n := b.q.filed.length
  have q := g.matrix.grid
  have o := g.matrix.order
  have e := g.order (leftTime (z t x a))
  unfold Window.Preferred Window.axes at e
  unfold Branched.anchored at o
  rw [Window.axes,b.q.filed.length] at q
  rw [b.q.filed.length] at o e
  rw [l]
  obtain ⟨A,r,C,M,y,f⟩ := q
  rw [(printed b.c.stack.root.data).1,(printed b.c.stack.root.data).2] at y
  refine ⟨b.U,b.H,b.fu,_,_,_,A,r,C,M,b.begin a m,?_,⟨?_,b.q.filed.trace.depth,e⟩,y,?_,?_⟩
  · exact o
  · exact Nat.mul_pos (by decide) (pos t (reset t x))
  · intro i
    dsimp only [values,updateRow]
    rw [store_same,tab_in _ _ (Nat.succ_lt_succ (i.isLt.trans_eq l.symm))]
    rfl
  intro i k d
  dsimp only [values,updateRow]
  rw [store_other _ _ (Nat.succ_ne_zero _)]
  exact f.value i k d

end Witness

namespace Completed
variable (g : Completed t x) (a : Mem F)
include g

theorem padded : Padding (z t x a).1.1.1.1.1.2 (size t x) (high t) (volume t) 1 := by
  obtain ⟨b⟩ := g.reset_ok.witness
  have r : t.rows < radius t * radius t := Nat.lt_succ_sqrt _
  have m : Digit.height (reset t x) ≤ 2*t.rows := g.reset_ok.openFrame.rows
  have w := g.pristine.span
  have p := (radius_bound t).2.1
  have e : Digit.height (reset t x) ≤ size t x :=
    b.c.stack.root.data.bound.trans_eq b.q.filed.length.symm
  have l := t.bounds
  change Padding (Digit.height (reset t x)) _ _ _ _
  unfold size high volume
  unfold span at *
  constructor <;> omega

theorem supported : Timeline.Track.Wide.Supported (size t x) (z t x a)
    (token t x) (high t) (volume t) := by
  have f := g.pristine
  have v := g.stay.supported
  have p : span t ≤ 10*volume t := by unfold volume;omega
  have w : size t x ≤ volume t := f.span.trans (by unfold volume;omega)
  have m : Digit.height x ≤ 2*t.rows := g.openFrame.rows
  have h := (radius_bound t).1
  have r : Digit.height x ≤ 2*high t := by unfold high;omega
  have d : Digit.width x ≤ 2*(t.pairs+t.rows) := g.openFrame.span
  have e := (Restart.resumed_count (pageAt t x)).trans
    ((g.openFrame.full.tenfold g.openFrame.ordered).trans
      (Nat.mul_le_mul_left _ (show Digit.width x ≤ volume t by unfold volume span;omega)))
  refine ⟨fun i _ => (f.empty i).thin,f.thin.trans p,?_,Restart.Wide.seed_primitive v _,?_⟩
  · intro i
    refine (Refill.Fast.ink_resume (y:=pageAt t x) v.valid v.ready.1 i.val).trans ?_
    change 6*Digit.height x+2 ≤ 16*high t
    have := t.bounds
    unfold high
    omega
  exact Rounds.Sweep.Wide.area_cap
    (width:=(Restart.directory (pageAt t x)).1.1.1.width) w v.ready.1.clipped.2 r e (high_bound t).1

end Completed
end NR15.Tier.Study
