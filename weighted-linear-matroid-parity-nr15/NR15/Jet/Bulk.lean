import NR15.Jet.Stem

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

abbrev path (q : Bay.Run x) := (stem x,run q,raw q)
abbrev base (q : Bay.Run x) := (path q,q.group)
abbrev batch (q : Bay.Run x) := (base q,q.whole)
abbrev settle (a : Return δ k x) := (batch a.q,a.z)
abbrev instanceIn (X : I → Attempt F c) (i : I) := (X i).input

variable (r : ∀ i, Fits (A i) (T i) (E i))
include r
theorem seek (p : 0 < δ) :
    Paced F (instanceIn X) (fun i => path (A i).q) T E := by
  have s := open_stem r p
  have y := s.snd.snd.fst
  have f := s.snd.snd.snd.snd.thenPaid
    ((descent (fun i => (A i).q)).mono (fun i => (r i).down))
  have m := (y.fst.snd.pair f.fst).thenFixed fixed_floor (budget r)
  exact s.pair (f.pair (m.pair y.snd.snd.snd))

theorem begin_batch (p : 0 < δ) :
    Paced F (instanceIn X) (fun i => base (A i).q) T E := by
  have w := seek r p
  have z := w.fst.snd.fst
  have b := w.fst.snd.snd.fst
  have j := b.fst.pair (z.fst.snd.pair w.fst.fst.snd.snd.fst)
  have k := b.snd.fst.pair (z.snd.fst.snd.pair b.snd.snd.fst)
  exact w.pair ((j.pair (k.pair w.snd.snd)).thenPaid
    ((batch_paid (fun i => (A i).q)).mono (fun i => (r i).reading)))

theorem combined (p : 0 < δ) :
    Paced F (instanceIn X) (fun i => batch (A i).q) T E := by
  have w := begin_batch r p
  have j := w.fst.fst.fst.snd.snd
  have v := w.fst.fst.snd.snd.snd
  have f := w.snd.pair v.fst.fst
  have y := f.pair ((j.fst.thenFixed enlarge (budget r)).pair w.fst.snd.snd)
  have d := j.snd.pair (v.snd.fst.snd.pair w.fst.snd.fst.fst.snd.snd)
  exact w.pair ((y.pair d).seq (((whole_paid (fun i => (A i).q) p).mono
    (fun i => (r i).whole)).cap (fun i => (r i).delay)))

theorem rise (p : 0 < δ) :
    Paced F (instanceIn X) (fun i => settle (A i)) T E := by
  have w := combined r p
  have s := w.fst.fst.fst.snd.snd
  have y := (s.fst.fst.pair (s.snd.fst.snd.pair w.snd.fst)).pair w.snd.snd
  have g := y.seq (((loaded (fun i => (A i).q)).mono (fun i => (r i).reading)).cap
    (fun i => (r i).time))
  have b := w.fst.fst.snd.fst.snd
  exact w.pair (((b.snd.pair b.fst).pair g).thenPaid ((climb A p).mono (fun i => (r i).climb)))


end NR15.Jet
