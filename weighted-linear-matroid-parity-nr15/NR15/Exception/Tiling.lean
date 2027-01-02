import NR15.Exception.Fund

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


open NR15.Root.Bands (Tiles)

variable (d₁ : 0 < δ)
  (z : ∀ i, Bounds (N₀ i) (H₀ i) (b₀ i) (k₀ i) (r₀ i) (l₀ i) (s₀ i))
  (w : ∀ i, Thin (b₀ i) (k₀ i) (r₀ i) (s₀ i) (A₀ i) (D₀ i))
include d₁ z w

theorem first_product :
    Tiles (fun i => scale (b₀ i)) (fun i => count (D₀ i)) l₀ s₀
      (fun i => count (D₀ i)+1) (fun i => b₀ i * b₀ i)
      (fun i => small (b₀ i) (k₀ i)) (fun _ => 2) (fun _ => 1)
      (fun i => fee δ (b₀ i) (k₀ i))
      (fun i => fund δ (N₀ i) (H₀ i) (b₀ i) (k₀ i)) 2 δ := by
  refine ⟨d₁, fun i => (z i).base, fun _ => Nat.zero_lt_succ _,
    fun i => Nat.mul_pos (z i).pos (z i).pos,
    ⟨fun _ => small_pos .., fun _ => small_limit .., fun i => (z i).small_fit (w i)⟩,
    ⟨by norm_num, by norm_num, fun i => (z i).long⟩,
    ⟨by norm_num, by norm_num, fun i => (z i).high⟩,
    fun i => ((z i).cap_fee δ).1, fun i => (z i).log_fee d₁.le,
    fun i => (z i).tiles_fund d₁.le (Bounds.count_short _)⟩

theorem last_product :
    Tiles (fun i => scale (b₀ i)) r₀ l₀ (fun i => count (D₀ i))
      b₀ (fun i => b₀ i * b₀ i)
      (fun _ => 1) (fun _ => 2) (fun i => small (b₀ i) (k₀ i))
      (fun i => fee δ (b₀ i) (k₀ i))
      (fun i => fund δ (N₀ i) (H₀ i) (b₀ i) (k₀ i)) 2 δ := by
  refine ⟨d₁, fun i => (z i).base, fun i => (z i).pos,
    fun i => Nat.mul_pos (z i).pos (z i).pos,
    ⟨by norm_num, by norm_num, ?_⟩,
    ⟨by norm_num, by norm_num, fun i => (z i).long⟩,
    ⟨fun _ => small_pos .., fun _ => small_limit .., ?_⟩,
    fun i => ((z i).cap_fee δ).2, fun i => (z i).log_fee d₁.le,
    fun i => (z i).tiles_fund d₁.le (edge _ _)⟩
  · intro i
    rw [Real.rpow_one]
    exact Nat.cast_le.mpr (by unfold scale; omega)
  intro i
  exact (Nat.cast_le.mpr (Nat.le_succ _)).trans ((z i).small_fit (w i))


end NR15.Exception.Kernel
