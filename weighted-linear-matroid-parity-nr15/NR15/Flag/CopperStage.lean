import NR15.Flag.CopperBound
import NR15.Flag.TorchHeavy
/-! The complete heavy event producer. The two colours, sparse
physical debit and labels refer to the same solver run. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Copper
open NR53 NR53.Front NR53.Phys NR53.Phys.Bands Finset Module
open NR15.Run NR15.Tier NR15.Flag.Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

open NR15.Flag.Ordered NR15.Root.DNS

open NR15.Root NR15.Root.Loom NR15.Root.Flag


abbrev Order (F : Type) := Bench F × Torch.Page F × Mem ℕ × ℤ × ℕ
abbrev Yield (F : Type) := Reply F × Sluice.Entry F

def command (w : Order F × Reply F) : Control F :=
  let u := w.1.1
  let p := u.2.1.2.2.2
  let a := (Deck.row u.1.1 u.1.2).1.2.2
  let h : ℤ := ↑u.2.2.1.2
  ((w.2.1.1,u.2.2.1),(p,a,p+h+h),w.2.1.2,w.1.2.2.2.2)
def transfer (w : Order F) (p : Torch.Pair F) : Torch.Issue F :=
  (((w.2.1,w.2.2.1),w.1.2.1.2.2.1),w.2.2.2.1,w.2.2.2.2,p)
def entry (w : Order F × Reply F) := Torch.issue (transfer w.1 (frames (command w)))

theorem fixed_command : Fixed F (@command F) := by
  let u : Fixed F (id : Order F × Reply F → _) := Fixed.var
  have b := u.fst.fst
  have a : Fixed F (fun w : Order F × Reply F =>
      (Deck.row w.1.1.1.1 w.1.1.1.2).1.2.2) := by circuit
  have h := b.snd.snd.fst.snd.asInt
  have p := b.snd.fst.snd.snd.snd
  exact (u.snd.fst.fst.pair b.snd.snd.fst).pair
    ((p.pair (a.pair ((p.plus h).plus h))).pair (u.snd.fst.snd.pair u.fst.snd.snd.snd.snd))

def Built (J : Relay.Solver F) (w : Order F) (y : Yield F) (t : ℝ) :=
  Runs J w.1 y.1 t ∧ Within (command (w,y.1)) t ∧
    ((Torch.seats w.2.1).1:ℝ) ≤ t ∧ y.2 = entry (w,y.1)

theorem total (J : Relay.Solver F) : Bill F (Built J) := by
  apply Bill.uniform
  intro I w y T g
  have b : Budget T := by
    intro i
    obtain ⟨_,_,_,_,_,c,_⟩ := (g i).1
    exact c.lo
  have u := (Fixed.var (F:=F)).paid w b
  have r := u.fst.seq ((bill J).paid (b:=fun i => (y i).1) (fun i => (g i).1))
  have d := (u.pair r).thenFixed fixed_command b
  have z := d.seq (paid_frames b (fun i => (g i).2.1))
  have t := (u.pair z).thenFixed
    (show Fixed F (fun v : Order F × Torch.Pair F => transfer v.1 v.2) by circuit) b
  exact (r.pair (t.seq (Torch.paid_issue b (fun i => (g i).2.2.1)))).congr
    (fun i => Prod.ext rfl (g i).2.2.2.symm)

end NR15.Flag.Aux.Copper

