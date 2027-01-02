import NR15.Tier.MixTape
/-! Every entry in the two rectangular writes uses a fixed number
of accesses to the precomputed products. -/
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
namespace Mixer
variable {I : Type*} (a : I → Hybrid F)
  (α : Passes F σ) (β : SignedTerminal.Solver α) {N R : I → ℕ}
  {θ : I → ℝ} {δ : ℝ}
  (p : 0 < δ) (v : ∀ i, (a i).Bounds (N i) (R i) (θ i))
include p v


theorem pay_initial :
    Paid F (maps a α β) (fun i => Gallery.initial (maps a α β i)) (bill N R θ δ) := by
  apply Fixed.payRect (show Fixed F (Gallery.width (F:=F)) by circuit)
    (show Fixed F (Gallery.height (F:=F)) by circuit)
    (show Fixed F (fun z : (Gallery F × ℕ) × ℕ =>
      let e := z.1.1
      if Gallery.charge e z.1.2 z.2 = 0 then
        Fold.edgeAt (Gallery.height e) (Mixed.row e.1.2) z.2 z.1.2 else 0) by circuit)
    _ (budget a p v)
  intro i
  obtain ⟨r,s,t⟩ := (v i).area p (v i).height (v i).width
  exact ⟨s,r,(mul_comm _ _).le.trans t⟩

theorem pay_first : Paid F (panels a α β R) (first a α β R) (bill N R θ δ) := by
  have u := Paid.input (F:=F) (a:=panels a α β R) (T:=bill N R θ δ)
  have k := u.fst.fst.pair (u.fst.fst.seq (pay_colors a α β p v))
  exact ((u.snd.pair u.fst.fst.fst.fst.fst.fst).pair
    ((Fixed.bit true).paid _ (budget a p v))).pair
    (k.pair (u.fst.seq (pay_initial a α β p v)))

abbrev Side (F : Type) := (Tape × Passage F) × Mem (Mem ℕ × Grid F)

def cellAt (a : Side F) (i k : ℕ) :=
  let u := a.1.2
  let e := Passage.scene u
  let j := Blend.owner e k
  let c := a.2 j
  if Blend.on e k then
    if Blend.grade e k = 0 then Passage.G u i j else c.2 i (c.1 (Blend.offset e k - 1))
  else Passage.G u i k

theorem pay_left : Paid F (panels a α β R)
    (fun i => Gallery.left (maps a α β i) (R i)) (bill N R θ δ) := by
  have b := pay_first a α β p v
  have u := Paid.input (F:=F) (a:=panels a α β R) (T:=bill N R θ δ)
  apply ((u.fst.snd.pair b).pair (b.seq (first_product a α β p v))).seq
  apply Fixed.payRect (show Fixed F (fun z : Side F => Tape.dark z.1.1) by circuit)
    (show Fixed F (fun z : Side F => Passage.n z.1.2) by circuit)
    (show Fixed F (fun z : (Side F × ℕ) × ℕ =>
      cellAt z.1.1 z.2 (Tape.src z.1.1.1.1 z.1.2)) by circuit) _ (budget a p v)
  intro i
  exact (v i).area p ((v i).dark α β) (v i).width

theorem pay_last : Paid F (panels a α β R) (last a α β R) (bill N R θ δ) := by
  have u := Paid.input (F:=F) (a:=panels a α β R) (T:=bill N R θ δ)
  have k := u.fst.fst.pair (u.fst.fst.seq (pay_colors a α β p v))
  have d := u.fst.thenFixed (show Fixed F (Gallery.m (F:=F)) by circuit) (budget a p v)
  exact ((u.snd.pair d).pair ((Fixed.bit false).paid _ (budget a p v))).pair
    (k.pair (pay_left a α β p v))

theorem pay_result : Paid F (panels a α β R)
    (fun i => Gallery.result (maps a α β i) (R i)) (bill N R θ δ) := by
  have b := pay_last a α β p v
  have u := Paid.input (F:=F) (a:=panels a α β R) (T:=bill N R θ δ)
  apply ((u.fst.snd.pair b).pair (b.seq (last_product a α β p v))).seq
  apply Fixed.payRect (show Fixed F (fun z : Side F => Tape.dark z.1.1) by circuit)
    (show Fixed F (fun z : Side F => Tape.size z.1.1) by circuit)
    (show Fixed F (fun z : (Side F × ℕ) × ℕ =>
      cellAt z.1.1 z.1.2 (Tape.src z.1.1.1.1 z.2)) by circuit) _ (budget a p v)
  intro i
  exact (v i).area p ((v i).dark α β) ((v i).len α β)

end Mixer
end NR15.Tier.Market
