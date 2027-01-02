import NR15.Flag.Hearth
import NR15.Flag.BrineStage
import NR15.Flag.MarbleOffer
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Hearth
open NR53 NR53.Front NR53.Phys NR53.Phys.Bands Finset Module
open NR15.Run NR15.Tier NR15.Flag.Numerical NR15.Flag.Ordered NR15.Root
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

open Station.Menu

open Pale

abbrev WhiteJob (F : Type) := Brine.Order F × Ids × ℕ × ℕ
abbrev Bid (F : Type) := WhiteJob F × Grid F

def paleOffer (w : Brine.Order F) :=
  Flood.offer (Slip.draft (Brine.job w.1)) w.1.2.1 (Brine.entry w)

def paleClose (w : Brine.Order F) : Effect F :=
  let u := Brine.result w
  let v := Slip.draft (Brine.job w.1)
  ((u.2,Station.Menu.white (paleOffer w),u.1.1.1),u.1.1.2,w.2.2 + Torch.swing w.2.1,
    Batch.base v + Batch.width v)

def applyWhite (w : Bid F) : Trial F :=
  ((w.1.1.2.1,w.1.1.1.2.1,w.1.2),w.2,paleClose w.1.1)

def endWhite (w : Bid F) := sealOut (applyWhite w)

def spent (δ : ℝ) (w : Bid F) (t : ℝ) :=
  (Brine.cost w.1.1:ℝ) ≤ t ∧ ∃ p, 1 ≤ p ∧ p ≤ t ∧
    Chamber.ok δ p (refresh (applyWhite w))

theorem paid_pale {a : ι → Brine.Order F} (d : Budget T)
    (v : ∀ i, (Brine.cost (a i):ℝ) ≤ T i) :
    Paid F a (paleClose ∘ a) T := by
  have w := Brine.paid (w:=a) d v
  have p : Fixed F (fun y : Brine.Order F × Brine.Yield F =>
      (((2*y.1.1.1.1.2.2.1,y.1.1.1.2.2.2.1),y.2.1.2),y.1.1.2.1,y.2.2)) := by circuit
  have o : Paid F a (paleOffer ∘ a) T := (Paid.input.pair w).seq (p.paid _ d)
  have r (i) : ((paleOffer (a i)).1.1.1:ℝ) ≤ T i := by
    apply le_trans _ (v i)
    apply Nat.cast_le.mpr
    let v := Slip.draft (Brine.job (a i).1)
    have u : Batch.width v ≤ Batch.tally v := by unfold Batch.tally;omega
    apply u.trans
    change _ ≤ 1 + _ + _ + Batch.tally v + _
    omega
  have b := o.seq (paid_white d r)
  have k := Fixed.var (F:=F) (X:=Brine.Order F)
  have s := (k.snd.snd.plus
    ((Torch.fixed_rise k.snd.fst).minus (Torch.fixed_base k.snd.fst))).paid a d
  have n := o.seq ((show Fixed F (fun y : White F => y.1.1.2 + y.1.1.1) by circuit).paid _ d)
  exact (w.snd.pair (b.pair w.fst.fst.fst)).pair (w.fst.fst.snd.pair (s.pair n))

theorem paid_end {w : ι → Bid F} (d : 0 < δ)
    (h : ∀ i, spent δ (w i) (T i)) : Paid F w (endWhite ∘ w) T := by
  choose p m e v using fun i => (h i).2
  have b : Budget T := fun i => le_trans (m i) (e i)
  have i := (Fixed.var (F:=F)).paid w b
  have g := i.fst.fst.seq (paid_pale b (fun i => (h i).1))
  have u : Paid F w (applyWhite ∘ w) T :=
    (i.fst.fst.snd.fst.pair (i.fst.fst.fst.snd.fst.pair i.fst.snd)).pair (i.snd.pair g)
  exact u.seq ((paid_seal d (g:=applyWhite ∘ w) m v).mono e)

end NR15.Flag.Aux.Hearth
