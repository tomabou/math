import NR15.Firth.Rate
import NR15.Firth.Link
import NR15.Firth.Prepare
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Firth

open NR53 NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart
open NR53.Substitute.Pool NR15.Flag NR15.Flag.Renew NR15.Cedar Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Digit.Stage F} {s : Digit.Frame F} {u : Ordinary.Answer}
  {b m n h k N M D G H Q g : ℕ} {o : Root.Output} {grid : Grid F}
  {T : I → Digit.Stage F} {X : I → Digit.Frame F} {U : I → Ordinary.Answer}
  {H₁ P₁ R₁ Q₁ K₁ : I → ℕ} {B : I → ℝ}


open NR15.Tier.Market
structure Ready (δ : ℝ) (t : Digit.Stage F) (s : Digit.Frame F)
    (o : Root.Output) (N H G D : ℕ) (grid : Grid F) : Prop where
  base : Press.Ready δ t s (Crest.answer t s o) H G N D
  ticket : Ticket δ (page t s (Crest.answer t s o)) N H G (amount t o) (fee δ N H G (amount t o))
  partialRead : Lift t s o H grid

theorem ready (m : Crest.Marked t s) (v : Root.Correct t s g o)
    (w₀ : Mast.Clean s) (b₀ : Canonical (warehouse s)) (c₀ : Cedar.Unique (warehouse s))
    (a : Press.Ready δ t s (Crest.answer t s o) H G N D)
    (h : 13*(Digit.width s+1) ≤ N) (d : Window.Stored (warehouse s) grid) :
    Ready δ t s o N H G D grid := by
  let : NeZero (Digit.width s) := Crest.width_pos m.stored
  obtain ⟨b,j⟩ := prepare a h
  obtain ⟨e,l⟩ := link m v w₀ b₀ c₀ j d
  exact ⟨a,grant a j.funded e,l⟩

variable {O : I → Root.Output} {W : I → Grid F}
theorem pay_start (p : 0 < δ)
    (a : ∀ i, Ready δ (T i) (X i) (O i) (P₁ i) (H₁ i) (K₁ i) (R₁ i) (W i)) :
    Paid F (fun i => (Renew.input (T i) (X i) (Crest.answer (T i) (X i) (O i)),H₁ i,W i))
      (fun i => start (T i) (X i) (O i) (H₁ i) (W i))
      (fun i => fee δ (P₁ i) (H₁ i) (K₁ i) (amount (T i) (O i))) := by
  have b := (Press.pay_page (fun i => (a i).base)).mono
    (fun i => show Press.bill δ (H₁ i) (K₁ i) (P₁ i) ≤
      fee δ (P₁ i) (H₁ i) (K₁ i) (amount (T i) (O i)) from le_max_left _ _)
  exact ((Paid.input.fst.seq b).pair Paid.input.snd).seq
    (paid p (fun i => (a i).ticket) W)


end NR15.Firth
