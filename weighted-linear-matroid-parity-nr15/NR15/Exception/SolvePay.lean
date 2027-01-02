import NR15.Exception.ExactPay
import NR15.Exception.RankPay
import NR15.Exception.CheapLoop
import NR15.Exception.SelectPay
import NR15.Exception.Narrow
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Exception.Kernel

open NR53 NR15.Compact NR15.Scatter Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r M i j e : ℕ}
  {A B X Y V : Grid F} {p : Mem ℕ} {D : Directory}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ}
  {r₀ l₀ N₀ H₀ b₀ k₀ s₀ t₀ : ι → ℕ} {p₀ : ι → Mem ℕ}
  {A₀ X₀ Y₀ : ι → Grid F} {D₀ : ι → Directory}


variable {Z : Type} {a₀ : ι → Z}
local notation "T" => fun i => fund δ (N₀ i) (H₀ i) (b₀ i) (k₀ i)

theorem pay_correct (d₁ : 0 < δ)
    (z : ∀ i, Bounds (N₀ i) (H₀ i) (b₀ i) (k₀ i) (r₀ i) (l₀ i) (s₀ i))
    (w : ∀ i, Thin (b₀ i) (k₀ i) (r₀ i) (s₀ i) (A₀ i) (D₀ i))
    (pb : Paid F a₀ b₀ T) (pr : Paid F a₀ r₀ T) (pl : Paid F a₀ l₀ T) (ps : Paid F a₀ s₀ T)
    (pp : Paid F a₀ p₀ T) (pa : Paid F a₀ A₀ T) (px : Paid F a₀ X₀ T) (pd : Paid F a₀ D₀ T) :
    Paid F a₀ (fun i => corrected (r₀ i) (l₀ i) (s₀ i) (p₀ i) (A₀ i) (X₀ i) (D₀ i)) T := by
  have b : Budget T := fun i => (z i).big d₁.le
  have q := fun i => (z i).raw d₁.le
  have x := pay_exact d₁ z w pb pr pl ps pp pa px pd
  have v := ((pr.pair ps).pair (pp.pair (pa.pair pd))).seq (paid_rank z p₀ A₀ D₀
    (fun i => (w i).runs) b q)
  have e := product_two d₁ z w pb pd pr pl v x
  have y := ((((pr.pair pl).pair (pp.pair (pa.pair pd))).pair px).pair ps).seq
    (paid_cheap z w p₀ X₀ b q)
  have f : Fixed F (fun v : (((ℕ × ℕ) × Grid F × Grid F) × ℕ) × ℕ =>
      v.1.1.2.1 v.1.2 v.2 + v.1.1.2.2 v.1.2 v.2) := by circuit
  exact ((pr.pair pl).pair (y.pair e)).seq
    (Fixed.left.fst.payRect Fixed.left.snd f _ b fun i =>
      rect_cost ((Nat.cast_le.mpr (z i).output).trans (q i)))

def task (b k r l s : ℕ) (p : Mem ℕ) (A X : Grid F) := ((b,k),(r,l,s),p,A,X)

theorem pay_solve (d₁ : 0 < δ)
    (z : ∀ i, Bounds (N₀ i) (H₀ i) (b₀ i) (k₀ i) (r₀ i) (l₀ i) (s₀ i))
    (w : ∀ i, Few (k₀ i) (r₀ i) (s₀ i) (A₀ i))
    (p : ι → Mem ℕ) (X : ι → Grid F) :
    Paid F (fun i => task (b₀ i) (k₀ i) (r₀ i) (l₀ i) (s₀ i) (p i) (A₀ i) (X i))
      (fun i => solve (b₀ i) (k₀ i) (r₀ i) (l₀ i) (s₀ i) (p i) (A₀ i) (X i))
      (fun i => bill δ (N₀ i) (H₀ i) (b₀ i) (k₀ i)) := by
  have b : Budget T := fun i => (z i).big d₁.le
  have q := fun i => (z i).raw d₁.le
  let a := fun i => task (b₀ i) (k₀ i) (r₀ i) (l₀ i) (s₀ i) (p i) (A₀ i) (X i)
  have f : Paid F a a T := Paid.input
  have m := f.snd.fst
  have v := f.snd.snd
  have y := (f.fst.pair ((m.fst.pair m.snd.snd).pair v.snd.fst)).seq (paid_select z A₀ b q)
  exact release (pay_correct d₁ z (fun i => narrow (w i) (z i).marks _) f.fst.fst
    m.fst m.snd.fst m.snd.snd v.fst v.snd.fst v.snd.snd y)


end NR15.Exception.Kernel
