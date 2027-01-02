import NR15.Jet.Basin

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

theorem physical (p : 0 < δ) {U : I → Grid F}
    (w : Paced F (instanceIn X) U T E) :
    Paced F (instanceIn X) (fun i => (A i).canvas (U i)) T E := by
  have g := (open_stem r p).snd.snd.fst.fst
  have d := (deliver r p).thenPaid ((pay_profile A).mono (fun i => (r i).space))
  have v := g.pair (w.pair d.fst.snd.snd)
  exact v.thenPaid (paint_view (A:=A) Paid.input.fst.snd Paid.input.fst.fst
    Paid.input.snd.fst Paid.input.snd.snd (budget r) (fun i => (r i).reading))


end NR15.Jet
