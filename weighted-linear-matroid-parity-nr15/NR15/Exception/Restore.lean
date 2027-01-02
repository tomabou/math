import NR15.Exception.Pivot
import NR15.Exception.Response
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


theorem restore (pin : ∀ t < s, p t < r) (w : Runs D s)
    (u₀ : u ≤ s) (e : i < r) (h : j < l) (A X : Grid F) :
    state p A X u i j = cheap r l p A X D u i j +
    dot (rank r p A D u) (exactRows r l s p A X D) (count D) i j := by
  induction u generalizing i with
  | zero => simp [state,cheap,rank,scan,dot]
  | succ u ih =>
    have t : u < s := u₀
    let Y := cheap r l p A X D u
    let V := rank r p A D u
    let B := exactRows r l s p A X D
    have hit := w.right u t
    change state p A X u i j + A u i * state p A X u (p u) j =
      cheapStep r l p A D u Y i j + dot (rankStep r p A D u V) B (count D) i j
    rw [cheap_step e h,rank_step e A V B D p u j (fun a => (hit a).1),ih t.le e]
    by_cases f : mask D u
    · rw [ite_eq_left f,ite_eq_left f]
      have b : B (whereIs D u) j = state p A X u (p u) j := by
        unfold B
        rw [exact_value pin w (hit f).1 h,(hit f).2]
      rw [b,add_assoc]
    rw [ite_eq_right f,ite_eq_right f,ih t.le (pin _ t)]
    dsimp only [Y,V,B]
    ring

theorem corrected_value (pin : ∀ t < s, p t < r) (w : Runs D s)
    (e : i < r) (h : j < l) (A X : Grid F) :
    corrected r l s p A X D i j = state p A X s i j := by
  unfold corrected
  rw [rectangle_in _ e h,Rect.multiply_in e h,restore pin w le_rfl e h]


end NR15.Exception.Kernel
