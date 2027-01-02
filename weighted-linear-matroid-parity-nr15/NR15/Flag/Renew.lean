import NR15.Flag.Resume
import NR15.Flag.SlimPivot
import NR53.LaneReload

/-! Physical projection of the restart. The coordinate maps are
assembled separately, since they depend only on the pivot, not the
index and numerical order used by the next trial. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Renew
open NR53 NR53.Branched NR53.Phys NR53.Phys.Uncut
open NR53.Front NR53.Front.Archive
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {t : Digit.Stage F} {s : Digit.Frame F} {u : Ordinary.Answer}
  {m : Chart.Marks F} {δ : ℝ}

theorem Allowed.depth (a : Allowed t s u) (i : ℕ) :
    ((fresh t s u m).1.2.2.1.1.2 i).2.1 ≤ 10*Digit.width s :=
  ((file_towers (Restart.rejoin (Restart.along (page t s u))).1 i).2.trans
    (Restart.resumed_count (page t s u))).trans (a.initial.full.tenfold a.initial.ordered)

theorem clear (i : ℕ) : ClearTail ((fresh t s u m).1.2.2.1.1.2 i) :=
  Rounds.Sweep.vacant_after (page t s u) i

def input (t : Digit.Stage F) (s : Digit.Frame F) (u : Ordinary.Answer) :=
  (t.record s,u)
def time (δ : ℝ) (t : Digit.Stage F) (s : Digit.Frame F) :=
  Restart.depotTime δ t.pairs t.rows s.1.2.2.1.1
def lag (s : Digit.Frame F) := logFactor (6*Digit.height s + 2)

theorem Allowed.billing (a : Allowed t s u) (d : 0 < δ) :
    Restart.Invoice δ t.pairs t.rows s.1.2.2.1.1 (page t s u) :=
  Restart.invoice d a.initial.full a.initial.ordered (masks t u) a.changes a.sums

theorem Allowed.one (a : Allowed t s u) (d : 0 < δ) : 1 ≤ time δ t s :=
  (a.supported.one d).trans (a.billing d).time

abbrev System (F : Type) := ((Input F × Phase.TreeData) × Digit.Bare F) × Ordinary.Answer
def channel (x : System F) := Branched.sheet x.1.1.1.rows x.1.1.1.pairs
  x.1.2.1.2.2.1 x.1.2.1.2.2.2.2 x.1.2.1.1 x.2 x.1.2.1.2.2.2.1

theorem fixed_channel (F : Type) [Field F] [DecidableEq F] :
    Fixed F (channel (F:=F)) := by
  let v := Fixed.var (F:=F) (X:=System F)
  let w := v.fst.snd.fst.snd.snd
  exact w.fst.pair ((((v.fst.fst.fst.fst.snd.pair
    (v.fst.fst.fst.fst.fst.pair w.fst.fst.fst.fst.fst.fst)).pair
      (w.snd.snd.pair (v.fst.snd.fst.fst.pair v.snd)))).pair w.snd.fst)

variable {T : I → Digit.Stage F} {X : I → Digit.Frame F} {U : I → Ordinary.Answer}

theorem read_page (d : 0 < δ) (a : ∀ i, Allowed (T i) (X i) (U i)) :
    Paid F (fun i => input (T i) (X i) (U i))
      (fun i => Restart.limited (page (T i) (X i) (U i)))
      (fun i => time δ (T i) (X i)) :=
  (fixed_channel F).paid _ (fun i => (a i).one d)

theorem read_order (d : 0 < δ) (a : ∀ i, Allowed (T i) (X i) (U i)) :
    Paid F (fun i => input (T i) (X i) (U i))
      (fun i => order (T i) (X i) (U i))
      (fun i => time δ (T i) (X i)) := by
  have g := fun i => (a i).supported
  exact (read_page d a).seq (((Restart.control_grid d _ g).pair
    (Restart.control_order d _ g)).mono (fun i => ((a i).billing d).time))

theorem read_surface (d : 0 < δ) (a : ∀ i, Allowed (T i) (X i) (U i)) :
    Paced F (fun i => input (T i) (X i) (U i))
      (fun i => Restart.reduced (Restart.resume (page (T i) (X i) (U i))).1)
      (fun i => time δ (T i) (X i)) (fun i => lag (X i)) := by
  have g := fun i => (a i).supported
  exact ((read_page d a).paced _).seq (((Restart.control_surface d _ g).mono
    (fun i => ((a i).billing d).time)).cap (fun i => ((a i).billing d).read))

theorem merge (d : 0 < δ) (a : ∀ i, Allowed (T i) (X i) (U i)) {M : I → Chart.Marks F}
    (p : Paced F (fun i => input (T i) (X i) (U i)) M
      (fun i => time δ (T i) (X i)) (fun i => lag (X i))) :
    Paced F (fun i => input (T i) (X i) (U i))
      (fun i => (Digit.bare (fresh (T i) (X i) (U i) (M i)),order (T i) (X i) (U i)))
      (fun i => time δ (T i) (X i)) (fun i => lag (X i)) := by
  have x := Paced.input (a:=fun i => input (T i) (X i) (U i)) (F:=F)
    (T:=fun i => time δ (T i) (X i)) (Q:=fun i => lag (X i))
  have v := x.fst.snd
  have f := x.snd.pair (v.fst.snd.fst.pair (read_surface d a))
  exact (f.pair (v.snd.fst.pair p)).pair ((read_order d a).paced _)

end NR15.Flag.Renew

