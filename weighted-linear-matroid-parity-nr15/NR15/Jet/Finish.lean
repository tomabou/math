import NR15.Jet.Bulk
import NR15.Jet.Serial
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Jet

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
open NR15.Bay NR53.Repair.Actual.Forest NR53.Phys.Uncut
variable {x : Attempt F c} {Y : Type} {a : I → Y} {T : I → ℝ} {E : I → ℕ}
  {X : I → Attempt F c} {A : ∀ i, Return δ k (X i)}

variable (r : ∀ i, Fits (A i) (T i) (E i))
include r

theorem slips (p : 0 < δ) :
    Paced F (instanceIn X) (fun i => slipsIn (A i)) T E := by
  have w := rise r p
  have s := w.fst.fst.fst.fst.snd.snd.fst
  exact (s.fst.fst.pair w.snd.fst).pair w.fst.snd.fst.fst

theorem update (p : 0 < δ) :
    Paced F (instanceIn X) (fun i => (A i).memory) T E := by
  have w := begin_batch r p
  have b := w.fst.fst.snd
  have z := b.snd.fst.snd
  have j := b.fst.fst.snd.pair
    (z.fst.pair (z.snd.fst.pair b.fst.snd.snd.snd.snd))
  have l := (w.fst.snd.snd.pair j).thenPaid
    ((prev_paid (fun i => (A i).q)).mono (fun i => (r i).reading))
  have d := (w.snd.pair (z.snd.fst.pair l)).seq
    (((marks_paid (fun i => (A i).q)).mono (fun i => (r i).marks)).cap (fun i => (r i).delay))
  have e := j.fst.pair (z.fst.pair (z.snd.fst.pair d))
  exact ((slips r p).pair e).thenPaid ((mem_paid A).mono (fun i => (r i).last))

theorem deliver (p : 0 < δ) :
    Paced F (instanceIn X) (fun i => source (A i)) T E := by
  have w := open_root r p
  have h := w.snd.fst.fst
  have a := (w.fst.fst.snd.fst.snd.fst.fst.pair h).pair h.fst.fst
  exact a.pair ((slips r p).thenPaid ((board A).mono (fun i => (r i).last)))

theorem screen (p : 0 < δ) :
    Paced F (instanceIn X) (fun i => film (A i)) T E := by
  have g := (deliver r p).thenPaid ((pay_profile A).mono (fun i => (r i).space))
  exact g.seq (((pay_film A).mono (fun i => ((FitTime (A i) p).1.trans (r i).pre))).cap
    (fun i => (FitTime (A i) p).2.trans (r i).time))

theorem numbered (p : 0 < δ) :
    Paced F (instanceIn X) (fun i => serial (A i)) T E :=
  ((deliver r p).pair ((slips r p).thenPaid ((pay_keys A).mono (fun i => (r i).last)))).thenPaid
    ((pay_serial A).mono (fun i => (r i).space))

abbrev file (a : Return δ k x) := (Digit.bare a.frame,serial a)

theorem write (p : 0 < δ) :
    Paced F (instanceIn X) (fun i => file (A i)) T E := by
  have y := (open_root r p).snd.fst.fst.fst
  have g := y.fst.pair (y.snd.fst.pair (screen r p))
  exact (g.pair (y.fst.fst.pair (update r p))).pair (numbered r p)


end NR15.Jet
