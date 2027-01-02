import NR15.Exception.GuessLoop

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



local notation "T" => fun i => fund δ (N₀ i) (H₀ i) (b₀ i) (k₀ i)

theorem pay_adapt (d₁ : 0 < δ)
    (z : ∀ i, Bounds (N₀ i) (H₀ i) (b₀ i) (k₀ i) (r₀ i) (l₀ i) (s₀ i))
    (w : ∀ i, Few (k₀ i) (r₀ i) (s₀ i) (A₀ i))
    (p : ι → Mem ℕ) (X : ι → Grid F) :
    Paid F (fun i => task (b₀ i) 0 (r₀ i) (l₀ i) (s₀ i) (p i) (A₀ i) (X i))
      (fun i => adaptive (b₀ i) (r₀ i) (l₀ i) (s₀ i) (p i) (A₀ i) (X i))
      (fun i => bill δ (N₀ i) (H₀ i) (b₀ i) (k₀ i)) := by
  have b : Budget T := fun i => (z i).big d₁.le
  have q := fun i => (z i).raw d₁.le
  let a := fun i => task (b₀ i) 0 (r₀ i) (l₀ i) (s₀ i) (p i) (A₀ i) (X i)
  have f : Paid F a a T := Paid.input
  have m := f.snd.fst
  have v := f.snd.snd
  have y := (f.fst.fst.pair ((m.fst.pair m.snd.snd).pair v.snd.fst)).seq (pay_explore z A₀ b q)
  exact release (pay_correct d₁ z (fun i => selected (w i) (z i).marks _) f.fst.fst
    m.fst m.snd.fst m.snd.snd v.fst v.snd.fst v.snd.snd y)




end NR15.Exception.Kernel
