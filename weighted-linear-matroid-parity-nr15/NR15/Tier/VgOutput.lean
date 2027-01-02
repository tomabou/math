import NR15.Tier.VgPanels
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}
open NR15.Flag.Ordered NR15.Root
namespace Erased
theorem entry_eq (x : Passage F) :
    Passage.entry (trimPass x) = Passage.entry x := rfl

theorem left_eq (x : Gallery F) (r : ℕ) :
    Gallery.left (trimMaps x) r = Gallery.left x r := by
  rw [Gallery.left,left_in,entry_eq]
  rfl

theorem right_in (x : Gallery F) (r : ℕ) :
    Gallery.rightIn (trimMaps x) r = trimPass (Gallery.rightIn x r) := by
  rw [Gallery.rightIn,left_eq,Gallery.colors,
    show (trimMaps x).1 = trimBlend x.1 from rfl,shades_eq]
  rfl

theorem result_eq (x : Gallery F) (r : ℕ) :
    Gallery.result (trimMaps x) r = Gallery.result x r := by
  rw [Gallery.result,right_in,entry_eq]
  rfl

theorem meta_eq (x : Gallery F) :
    Gallery.metadata (trimMaps x) = Gallery.metadata x := rfl

theorem mask_eq (x : Gallery F) (y : Port.Answer) (n : ℕ) :
    Gallery.mask (trimMaps x) y n = Gallery.mask x y n := rfl

variable {I : Type*} (a : I → Hybrid F)
  (α : Passes F σ) (β : SignedTerminal.Solver α) {N R : I → ℕ}
  {θ : I → ℝ} {δ : ℝ}
  (p : 0 < δ) (v : ∀ i, (a i).Bounds (N i) (R i) (θ i))
include p v


theorem pay_roots : Paid F (maps a α β) (fun d => Gallery.roots (maps a α β d)) (bill N R θ δ) :=
  pay_plant (.num 0) (show Fixed F (Gallery.width (F:=F)) by circuit)
    (show Fixed F (fun z : Gallery F × ℕ => decide (Blend.role z.1.1 z.2 = 1)) by circuit)
    (show Fixed F (fun z : Gallery F × ℕ => Blend.owner z.1.1 z.2) by circuit)
    (show Fixed F (fun z : Gallery F × ℕ => Tape.loc z.1.2 z.2) by circuit)
    _ (budget a p v) (fun d => (v d).enough p (v d).width)

theorem pay_meta : Paid F (maps a α β) (fun d => Gallery.metadata (maps a α β d)) (bill N R θ δ) := by
  have b := budget a p v
  have l := fun d => (v d).enough p ((v d).len α β)
  have n : Fixed F (Gallery.n (F:=F)) := by circuit
  have y := n.payTab (.num 0) (show Fixed F
    (fun z : Gallery F × ℕ => Blend.role z.1.1 (Gallery.src z.1 z.2)) by circuit) (maps a α β) b l
  have z := n.payTab (.num 0) (show Fixed F
    (fun q : Gallery F × ℕ => Blend.grade q.1.1 (Gallery.src q.1 q.2)) by circuit) (maps a α β) b l
  have m := Paid.input.pair (pay_roots a α β p v)
  let y' := fun d : I => (maps a α β d,Gallery.roots (maps a α β d))
  have t := Fixed.payTab (Fixed.left.seq n) (.num 0)
    (show Fixed F (fun q : (Gallery F × Mem ℕ) × ℕ =>
      Gallery.address q.1.1 q.1.2 q.2) by circuit) y' b l
  exact y.pair ((m.seq t).pair z)


theorem pay_output : Paid F (panels a α β R) (output a α β R) (bill N R θ δ) := by
  have u := Paid.input (F:=F) (a:=panels a α β R) (T:=bill N R θ δ)
  have c := (show Fixed F (fun z : Gallery F => (Gallery.n z,Gallery.m z)) by circuit).paid
    (maps a α β) (budget a p v)
  have g := (pay_result a α β p v).congr (fun i => result_eq ((a i).gallery α β) (R i))
  have m := (pay_meta a α β p v).congr (fun i => meta_eq ((a i).gallery α β))
  exact (u.fst.seq c).pair (g.pair (u.fst.seq m))

theorem pay_both : Paid F (fun i => (amounts a α β i,R i))
    (fun i => (maps a α β i,output a α β R i)) (bill N R θ δ) := by
  have u := Paid.input (F:=F) (a:=fun i => (amounts a α β i,R i)) (T:=bill N R θ δ)
  have q := u.fst.seq (pay_maps a α β p v)
  exact q.pair ((q.pair u.snd).seq (pay_output a α β p v))

end Erased
end NR15.Tier.Market

