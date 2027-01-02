import NR15.Jet.Fits
import NR15.Jet.Seed
import NR15.Jet.Clock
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

theorem fixed_floor :
    Fixed F (fun v : ℕ × Slope.Panel F => Shoal.floor v.1 v.2) := by
  have v := Fixed.var (F:=F) (X:=ℕ × Slope.Panel F)
  have w := v.snd.fst.fst.fst
  have z := (Fixed.lit (F:=F) (X:=ℕ × Slope.Panel F) 0).empty
  have k := (w.fst.fst.pair v.fst).pair (w.snd.fst.pair (z.empty.pair z))
  have t := (k.pair w.snd.snd).pair
    ((Fixed.int 0).pair ((Fixed.num 0).pair (Fixed.num 0).empty))
  exact (t.pair ((Fixed.num 0).pair z.empty)).pair v.snd.fst.fst.snd

theorem paid_piece (X : I → Attempt F c) :
    Paid F (fun i => seed (X i)) (fun i => piece (X i)) (time X) := by
  have w := Paid.input (F:=F) (a:=fun i => seed (X i)) (T:=time X)
  have e := w.snd.snd.fst.snd.snd
  have d := e.fst.fst.fst.fst.fst
  have s := w.fst.fst.seq (Ordinary.Route.SquareRoot.paid_sqrt F _ (allowance X)
    (fun i => Nat.cast_le.mpr (rows_low (X i))))
  have l := (w.fst.pair (w.snd.fst.fst.pair (s.pair d.snd))).seq (shape (X:=X))
  have x := switches X
  exact (d.pair (e.snd.snd.pair (w.snd.snd.fst.fst.fst.pair e.snd.fst))).pair
    ((x.pair (roots X)).pair (((l.fst.pair x).pair l.snd).pair (cut X)))

abbrev root (x : Attempt F c) := (x.input,front x,block x,Bay.Run.start x)
abbrev stem (x : Attempt F c) := (root x,seed x,piece x)

variable (r : ∀ i, Fits (A i) (T i) (E i))
include r
theorem open_root (p : 0 < δ) :
    Paced F (fun i => (X i).input) (fun i => root (X i)) T E := by
  have w := Paced.input (F:=F) (a:=fun i => (X i).input) (T:=T) (Q:=E)
  have g := ((gate X).mono (fun i => (r i).space)).paced E
  have m := w.fst.snd.fst
  have b := m.fst.thenFixed hear (budget r)
  have y := g.seq (((enter X p).mono (fun i => (r i).pre)).cap (fun i => (r i).time))
  have f := (g.pair (b.pair m.snd.snd)).thenPaid ((opened X p).mono (fun i => (r i).start))
  exact w.pair (y.pair (b.pair f))

theorem open_stem (p : 0 < δ) :
    Paced F (fun i => (X i).input) (fun i => stem (X i)) T E := by
  have w := open_root r p
  have a := w.fst.fst.snd.fst.snd.fst
  have s : Paced F (fun i => (X i).input) (fun i => seed (X i)) T E :=
    a.fst.fst.fst.pair ((w.fst.fst.fst.pair a.snd.snd.fst).pair w.snd.fst.fst)
  exact w.pair (s.pair (s.thenPaid ((paid_piece X).mono (fun i => (r i).space))))


end NR15.Jet
