import NR15.Exception.Product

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
theorem saved (w : t < u) (p : Mem ℕ) (A : Grid F) (r s : ℕ) :
    (history r s p A u).2 t = vector s t p (history r s p A t).1 := by
  induction u with
  | zero => omega
  | succ u ih =>
    let z := history r s p A u
    change store z.2 u (vector s u p z.1) t = _
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ w) with c|c
    · rw [store_other _ _ c.ne]
      exact ih c
    subst t
    rw [store_same]

omit [DecidableEq F] in
theorem exact_value (pin : ∀ t < s, p t < r) (w : Runs D s)
    (e : i < count D) (h : j < l) (A X : Grid F) :
    exactRows r l s p A X D i j =
      state p A X (row D i) (p (row D i)) j := by
  have t := (w.valid i e).1
  rw [history_value pin t.le (pin _ t) h,exactRows,Rect.multiply_in e h]
  let z := history r s p A (row D i)
  let B := gathered l s p X
  refine Eq.trans (b:=(∑ u : Fin s, vector s (row D i) p z.1 u.val * B u.val j)) ?_ ?_
  · apply sum_congr rfl
    intro a _
    rw [selectRows,rectangle_in _ e a.isLt,saved t]
  rw [vector_product t,add_comm,show B (row D i) j = X (p (row D i)) j from rectangle_in _ t h]


end NR15.Exception.Kernel
