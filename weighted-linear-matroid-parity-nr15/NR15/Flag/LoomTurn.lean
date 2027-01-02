import NR15.Flag.LoomWalk
import NR15.Flag.LoomBox
import NR53.FixedLogic

/-! Uniform evaluation of one level. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Loom
open NR53 Finset
variable {F : Type} [Field F] [DecidableEq F]
  {X Y : Type} {ι : Type*} {δ : ℝ}
  {u v m n d i j k b w l t a c h : ℕ}
  {T V : ι → ℝ}

open Dyad
variable {x : Board F} {y : Group F}

theorem paid_turn (e : 0 < δ) (a : ι → Board F × State F)
    (h : ∀ i, 0 < (a i).2.1) :
    Paid F a (fun i => turn (a i).1 (a i).2) (fun i => amount δ (a i).1) := by
  let T := fun i => amount δ (a i).1
  have b : Budget T := fun i => amount_one e _
  have p := Paid.input (F:=F) (a:=a) (T:=T)
  have g := (p.fst.pair p.snd.fst).seq (paid_layer e _ h)
  have t := p.thenFixed ((Fixed.num 2).times Fixed.var.snd.fst) b
  let r := fun i => (a i,layer (a i).1 (a i).2.1)
  have v := Fixed.var (F:=F) (X:=(Board F × State F) × Mem (Grid F))
  let f := fun z : (((Board F × State F) × Mem (Grid F)) × ℕ) × ℕ =>
    let w := z.1.1.1.2.1
    z.1.1.1.2.2 z.1.2 z.2 + z.1.1.2 (z.1.2/w) (z.1.2%w) z.2
  have u := v.fst.fst.fst.fst.payRect v.fst.fst.fst.snd.fst
    (show Fixed F f by unfold f; circuit) r b (fun i => box e _)
  exact t.pair ((p.pair g).seq u)

end NR15.Flag.Loom
