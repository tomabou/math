import NR15.Exception.Tiling
import NR15.Run.Compile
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


variable {Z : Type} {a₀ : ι → Z} {B₀ : ι → Grid F}

local notation "T" => fun i => fund δ (N₀ i) (H₀ i) (b₀ i) (k₀ i)
variable (d₁ : 0 < δ)
  (z : ∀ i, Bounds (N₀ i) (H₀ i) (b₀ i) (k₀ i) (r₀ i) (l₀ i) (s₀ i))
  (w : ∀ i, Thin (b₀ i) (k₀ i) (r₀ i) (s₀ i) (A₀ i) (D₀ i))
include d₁ z w

theorem product_one (b : Paid F a₀ b₀ T) (c : Paid F a₀ D₀ T)
    (s : Paid F a₀ s₀ T) (l : Paid F a₀ l₀ T)
    (x : Paid F a₀ B₀ T) (y : Paid F a₀ Y₀ T) :
    Paid F a₀ (fun i => Rect.multiply (B₀ i) (Y₀ i) (count (D₀ i)) (s₀ i) (l₀ i)) T := by
  have h := first_product d₁ z w
  have u := h.budget
  have p : Fixed F scale := by unfold scale; circuit
  have q : Fixed F (fun v : ℕ => v*v) := by circuit
  have j : Fixed F (fun d : Directory => count d+1) := by unfold count; circuit
  exact h.multiply (b.thenFixed p u) c.fst.fst.fst (c.thenFixed j u) (b.thenFixed q u) s l x y

theorem product_two (b : Paid F a₀ b₀ T) (c : Paid F a₀ D₀ T)
    (r : Paid F a₀ r₀ T) (l : Paid F a₀ l₀ T)
    (x : Paid F a₀ B₀ T) (y : Paid F a₀ Y₀ T) :
    Paid F a₀ (fun i => Rect.multiply (B₀ i) (Y₀ i) (r₀ i) (count (D₀ i)) (l₀ i)) T := by
  have h := last_product d₁ z w
  have u := h.budget
  have p : Fixed F scale := by unfold scale; circuit
  have q : Fixed F (fun v : ℕ => v*v) := by circuit
  exact h.multiply (b.thenFixed p u) r b (b.thenFixed q u) c.fst.fst.fst l x y


end NR15.Exception.Kernel
