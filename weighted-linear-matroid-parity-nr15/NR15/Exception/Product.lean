import NR15.Exception.Kernel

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


omit [DecidableEq F] in
theorem row_product (B : Grid F) (i j : ℕ) (h : i < s) :
    (∑ u : Fin s, unitRow F i u.val * B u.val j) = B i j := by
  rw [sum_eq_single (⟨i,h⟩ : Fin s)]
  · simp [unitRow]
  · intro b _ e
    rw [unitRow,ite_eq_right (fun g => e (Fin.ext g)),zero_mul]
  · simp

omit [DecidableEq F] in
theorem update_product {x : Mem F} {a : F}
    (g : ∀ h < s, Y i h = V i h + a * x h) (B : Grid F) (j : ℕ) :
    dot Y B s i j = dot V B s i j + a * ∑ h : Fin s, x h.val * B h.val j := by
  simp only [dot,Finset.mul_sum,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro h _
  rw [g _ h.isLt,add_mul,mul_assoc]

omit [DecidableEq F] in
theorem vector_product (a : t < s) (V B : Grid F) (p : Mem ℕ) (j : ℕ) :
    (∑ h : Fin s, vector s t p V h.val * B h.val j) =
    dot V B s (p t) j + B t j := by
  rw [← row_product B t j a,dot,← sum_add_distrib]
  apply sum_congr rfl
  intro h _
  rw [vector,tab_in _ _ h.isLt,add_mul]

omit [DecidableEq F] in
theorem history_value (pin : ∀ t < s, p t < r) (w : u ≤ s) (e : i < r) (h : j < l)
    (A X : Grid F) :
    state p A X u i j =
      X i j + dot (history r s p A u).1 (gathered l s p X) s i j := by
  induction u generalizing i with
  | zero => simp [state,scan,dot,history]
  | succ u ih =>
    have t : u < s := w
    let z := history r s p A u
    have g (a : ℕ) (c : a < s) :
        (history r s p A (u+1)).1 i a = z.1 i a + A u i * vector s u p z.1 a := by
      change rectangle r s (fun i h => z.1 i h + A u i * vector s u p z.1 h) i a = _
      rw [rectangle_in _ e c]
    change state p A X u i j + A u i * state p A X u (p u) j = _
    rw [ih t.le e,ih t.le (pin _ t),update_product g,vector_product t]
    rw [show gathered l s p X u j = X (p u) j from rectangle_in _ t h]
    dsimp [z]
    ring


end NR15.Exception.Kernel
