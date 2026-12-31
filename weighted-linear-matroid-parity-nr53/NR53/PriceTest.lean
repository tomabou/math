import NR53.BundlePrice
import NR53.BiForm

/-! Zero-slack restriction commutes with the nonvanishing test
at total price zero. This controls cancellation of *all* terms,
including over fields of characteristic two. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I J U H : Type} [Field F] [Fintype I] [DecidableEq I]
  {D : Family F I U} {R : Hubs D H} {p s : I → ℤ}
  {B Z : Form F (I → F)} {c z : I → F}
  {w b u d : ℤ} {x y : Ext F (I → F)}

omit [Fintype I] in
theorem sum_weight (p : I → ℤ) (l : List I) (h : l.Nodup) :
    weight p l = ∑ i ∈ l.toFinset, p i := by
  induction l with
  | nil => simp [weight]
  | cons i l ih =>
    obtain ⟨u,y⟩ := List.nodup_cons.mp h
    rw [weight_cons,ih y,List.toFinset_cons,sum_insert (by simpa)]

theorem vac_all {A : Matrix I I F} (a : Alt A) :
    vac ((matrixForm a).C (term F (univ : Finset I).toList)) ≠ 0 ↔ Regular A := by
  rw [term,Form.paired _ _ univ.nodup_toList (by simp)]
  have eq : (matrixForm a).table (axis F) = A := by
    ext i j
    exact matrix_at a i j
  rw [eq]

theorem price_test {A C : Matrix I I F} {a : Alt A} {e : Alt C}
    (h : Compatible p s (matrixForm a) (matrixForm e)) :
    (Regular A → 0 ≤ ∑ i, p i) ∧ (Regular C ↔ Regular A ∧ (∑ i, p i) = 0) := by
  have v := ((Exposure.of_term p s (univ : Finset I).toList).contract h).scalar
  rw [sum_weight _ _ univ.nodup_toList,Finset.toList_toFinset] at v
  rw [← vac_all e,← vac_all a,v.2]
  exact ⟨fun u => (v.1 u).1,by split <;> simp [*]⟩

variable [Fintype J] [DecidableEq J]

def restrictPrice (M : Matrix I J F) (u : I → ℤ) (v : J → ℤ) : Matrix I J F :=
  Matrix.of fun i j => if u i + v j = 0 then M i j else 0

theorem bi_price (M : Matrix I J F) (u : I → ℤ) (v : J → ℤ)
    (h : ∀ i j, M i j ≠ 0 → 0 ≤ u i + v j) :
    (Regular (biForm M) → 0 ≤ (∑ i, u i) + ∑ j, v j) ∧
    (Regular (biForm (restrictPrice M u v)) ↔
      Regular (biForm M) ∧ (∑ i, u i) + (∑ j, v j) = 0) := by
  let t := Sum.elim u v
  have l : Compatible t 0 (matrixForm (bi_alt M))
      (matrixForm (bi_alt (restrictPrice M u v))) := by
    intro i
    constructor
    · intro j m
      rw [matrix_at] at m
      refine ⟨?_,rfl⟩
      rcases i with i|i <;> rcases j with j|j
      · exact False.elim (m rfl)
      · exact h i j m
      · change -M j i ≠ 0 at m
        change 0 ≤ v i + u j; rw [add_comm]; exact h j i (neg_ne_zero.mp m)
      · exact False.elim (m rfl)
    · intro j
      rw [matrix_at,matrix_at]
      rcases i with i|i <;> rcases j with j|j
      · change (0:F) = if u i + u j = 0 then 0 else 0
        rw [ite_self]
      · rfl
      · change -(if u j + v i = 0 then M j i else 0) =
          if v i + u j = 0 then -(M j i) else 0
        rw [add_comm]; split <;> simp
      · change (0:F) = if v i + v j = 0 then 0 else 0
        rw [ite_self]
  simpa only [Fintype.sum_sum_type,t,Sum.elim_inl,Sum.elim_inr] using price_test l

end NR53.Wedge
