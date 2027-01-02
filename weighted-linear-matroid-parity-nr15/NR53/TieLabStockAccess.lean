import NR53.InitLabPeriodStripPay
import NR53.RedstartOutput
import NR53.ReaderRunSolve
import NR53.SparsePressFlight

/-! Retain saved slot heads, bounds and labels while taking the old book out of scope. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period.Stock
open Front Phys Packing Ordinary Restitch Recovery.Extract Substitute.Pool
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ} {Q : I → ℕ}
  {n m r k N K o : ℕ} {δ C : ℝ} {e : Engine F k δ}
  {z : Slim.Start F} {w : Launch F} {c : Stock F}
  {v : Recovery.Extract.Readout F} {a : I → Launch F} {s : I → Slim.Start F}

def reload (c : Stock F) (b : Recovery.Book F) : Stock F :=
  (c.1,c.2.1,c.2.2.1,c.2.2.2.1,b)

def noBook (c : Stock F) : Stock F := reload c (zeroBook F)

def oldBook (z : Slim.Start F) : Recovery.Book F :=
  (Restitch.rebuild z.1.1.1.1 z.2.1 z.2.2).2.2

theorem fixed_reload {u : X → Stock F} {p : X → Recovery.Book F}
    (x : Fixed F u) (y : Fixed F p) : Fixed F (fun i => reload (u i) (p i)) :=
  x.fst.pair (x.snd.fst.pair (x.snd.snd.fst.pair (x.snd.snd.snd.fst.pair y)))

/-! The command passed to the physical engine and the size of the three finite coordinate masks. -/
namespace Launch

def reload (w : Launch F) (b : Recovery.Book F) : Launch F :=
  (((Stock.reload w.1.1.1 b,w.1.1.2),w.1.2),w.2)

def noBook (w : Launch F) : Launch F := reload w (zeroBook F)

def span (w : Launch F) := (w.1.1.1.1.1.2+w.1.1.1.1.1.1)+w.2.1.1

structure Stored (w : Launch F) (z : Slim.Start F) : Prop where
  fits : Slim.Fits z
  pages : w.1.1.1.2.2.2.2 = oldBook z

theorem Stored.opened (v : Stored w z) : reload (noBook w) (oldBook z) = w := by
  rw [← v.pages];rfl

theorem fixed_reload {u : X → Launch F} {p : X → Recovery.Book F}
    (x : Fixed F u) (y : Fixed F p) : Fixed F (fun i => reload (u i) (p i)) :=
  (((Stock.fixed_reload x.fst.fst.fst y).pair x.fst.fst.snd).pair x.fst.snd).pair x.snd

theorem fixed_noBook {u : X → Launch F} (x : Fixed F u) :
    Fixed F (fun i => noBook (u i)) :=
  fixed_reload x (Restart.fixed_clear (F:=F) (X:=X)).snd.snd

theorem fixed_span {u : X → Launch F} (x : Fixed F u) :
    Fixed F (fun i => span (u i)) := by
  have q := x.fst.fst.fst.fst.fst
  exact (q.snd.inc q.fst).inc x.snd.fst.fst

end Launch

end NR53.Branched.Rescan.Period.Stock
