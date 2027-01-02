import NR15.Tier.VgTape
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
namespace Erased.Abstract
variable {I : Type*}
  (t : I → Gallery F) {R : I → ℕ} {B : I → ℝ} (h : Budget B)
  (u₀ : ∀ i, (Gallery.height (t i) : ℝ) ≤ B i ∧ (Gallery.width (t i) : ℝ) ≤ B i ∧
     (Gallery.height (t i) : ℝ) * Gallery.width (t i) ≤ B i)
  (u₁ : ∀ i, (Gallery.m (t i) : ℝ) ≤ B i ∧ (Gallery.width (t i) : ℝ) ≤ B i ∧
     (Gallery.m (t i) : ℝ) * Gallery.width (t i) ≤ B i)
  (u₂ : ∀ i, (Gallery.m (t i) : ℝ) ≤ B i ∧ (Gallery.n (t i) : ℝ) ≤ B i ∧
     (Gallery.m (t i) : ℝ) * Gallery.n (t i) ≤ B i)
  (c₀ : Paid F (fun i => (t i).1) (fun i => Blend.shades (t i).1) B)
  (f₀ : Paid F (fun i => Gallery.leftIn (t i) (R i))
    (fun i => Passage.product (Gallery.leftIn (t i) (R i))) B)
  (f₁ : Paid F (fun i => Gallery.rightIn (t i) (R i))
    (fun i => Passage.product (Gallery.rightIn (t i) (R i))) B)
include h u₀
theorem pay_initial :
    Paid F t (fun i => Gallery.initial (t i)) B := by
  apply Fixed.payRect (show Fixed F (Gallery.width (F:=F)) by circuit)
    (show Fixed F (Gallery.height (F:=F)) by circuit)
    (show Fixed F (fun z : (Gallery F × ℕ) × ℕ =>
      let e := z.1.1
      if Gallery.charge e z.1.2 z.2 = 0 then
        Fold.edgeAt (Gallery.height e) (Mixed.row e.1.2) z.2 z.1.2 else 0) by circuit)
    _ h
  intro i
  obtain ⟨r,s,t⟩ := u₀ i
  exact ⟨s,r,(mul_comm _ _).le.trans t⟩

include c₀
theorem pay_first : Paid F (fun i => (t i,R i)) (fun i => Gallery.leftIn (t i) (R i)) B := by
  have u := Paid.input (F:=F) (a:=fun i => (t i,R i)) (T:=B)
  have k := u.fst.fst.pair (u.fst.fst.seq c₀)
  exact ((u.snd.pair u.fst.fst.fst.fst.fst.fst).pair
    ((Fixed.bit true).paid _ h)).pair
    (k.pair (u.fst.seq (pay_initial t h u₀)))

abbrev Side (F : Type) := (Tape × Passage F) × Mem (Mem ℕ × Grid F)

def cellAt (a : Side F) (i k : ℕ) :=
  let u := a.1.2
  let e := Passage.scene u
  let j := Blend.owner e k
  let c := a.2 j
  if Blend.on e k then
    if Blend.grade e k = 0 then Passage.G u i j else c.2 i (c.1 (Blend.offset e k - 1))
  else Passage.G u i k

include u₁ f₀
theorem pay_left : Paid F (fun i => (t i,R i))
    (fun i => Gallery.left (t i) (R i)) B := by
  have b := pay_first t (R:=R) h u₀ c₀
  have u := Paid.input (F:=F) (a:=fun i => (t i,R i)) (T:=B)
  apply ((u.fst.snd.pair b).pair (b.seq f₀)).seq
  apply Fixed.payRect (show Fixed F (fun z : Side F => Tape.dark z.1.1) by circuit)
    (show Fixed F (fun z : Side F => Passage.n z.1.2) by circuit)
    (show Fixed F (fun z : (Side F × ℕ) × ℕ =>
      cellAt z.1.1 z.2 (Tape.src z.1.1.1.1 z.1.2)) by circuit) _ h
  intro i
  exact u₁ i

theorem pay_last : Paid F (fun i => (t i,R i)) (fun i => Gallery.rightIn (t i) (R i)) B := by
  have u := Paid.input (F:=F) (a:=fun i => (t i,R i)) (T:=B)
  have k := u.fst.fst.pair (u.fst.fst.seq c₀)
  have d := u.fst.thenFixed (show Fixed F (Gallery.m (F:=F)) by circuit) h
  exact ((u.snd.pair d).pair ((Fixed.bit false).paid _ h)).pair
    (k.pair (pay_left t h u₀ u₁ c₀ f₀))

include u₂ f₁
theorem pay_result : Paid F (fun i => (t i,R i))
    (fun i => Gallery.result (t i) (R i)) B := by
  have b := pay_last t h u₀ u₁ c₀ f₀
  have u := Paid.input (F:=F) (a:=fun i => (t i,R i)) (T:=B)
  apply ((u.fst.snd.pair b).pair (b.seq f₁)).seq
  apply Fixed.payRect (show Fixed F (fun z : Side F => Tape.dark z.1.1) by circuit)
    (show Fixed F (fun z : Side F => Tape.size z.1.1) by circuit)
    (show Fixed F (fun z : (Side F × ℕ) × ℕ =>
      cellAt z.1.1 z.1.2 (Tape.src z.1.1.1.1 z.2)) by circuit) _ h
  intro i
  exact u₂ i

end Erased.Abstract
end NR15.Tier.Market


