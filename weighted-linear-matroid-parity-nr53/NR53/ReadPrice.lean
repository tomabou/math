import NR53.CrossForm

/-! Preservation of the minimum under price-compatible pivot additions.
Only one direction of the price inequality is needed, including when
the corrections for a shortening branch are undone. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew Skew.Hubs Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  {D : Family F I U} {R : Hubs D H} {p s : I → ℤ} {x y : Ext F (I → F)}
  {w b : ℤ} {j : I} {L : Set I}
  {z c : I → F} {u r : ℤ} {B : Form F (I → F)}

omit [Fintype I] [DecidableEq I] in
theorem Bid.transfer {v : I → F} (a : Bid p u z r)
    (l : ∀ i, v i ≠ 0 → ∃ j, z j ≠ 0 ∧ p j ≤ p i)
    (m : ∀ i, z i ≠ 0 → ∃ j, v j ≠ 0 ∧ p j ≤ p i) :
    Bid p u v r := by
  have h (i) (e : v i ≠ 0) : r ≤ p i - u := by
    obtain ⟨j,q,d⟩ := l i e
    exact (a.1 _ q).trans (by omega)
  obtain ⟨i,e,w⟩ := a.2
  obtain ⟨j,q,d⟩ := m _ e
  exact ⟨h,j,q,by have := h j q; omega⟩

omit [Fintype I] [DecidableEq I] in
theorem Bid.shear {v d : I → F} {k : I → I} (a : Bid p u z r)
    (q : ∀ i, d i ≠ 0 → p (k i) ≤ p i ∧ d (k i) = 0)
    (b : ∀ i, v i = z i - d i * z (k i)) : Bid p u v r := by
  apply a.transfer
  · intro i h
    by_cases e : z i = 0
    · rw [b,e,zero_sub,neg_ne_zero] at h
      exact ⟨_,right_ne_zero_of_mul h,(q _ (left_ne_zero_of_mul h)).1⟩
    · exact ⟨_,e,le_rfl⟩
  · intro i h
    by_cases e : v i = 0
    · have m := sub_eq_zero.mp ((b i).symm.trans e)
      rw [m] at h
      obtain ⟨l,a⟩ := q _ (left_ne_zero_of_mul h)
      exact ⟨_,by rw [b,a,zero_mul,sub_zero]; exact right_ne_zero_of_mul h,l⟩
    · exact ⟨_,e,le_rfl⟩

end NR53.Wedge

namespace NR53.Skew.Hubs
open Matrix Finset Wedge
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {B : Matrix I I F} {c z : I → F} {p : I → ℤ} {u r : ℤ}

theorem Scene.preserve_bid (a : Scene R B c p u) (g : Guide E) (m : Bid p u z r) :
    Bid p u (g.pullRow z) r := by
  apply m.shear (k := g.point) (d := g.coeff)
  · intro i h
    unfold Guide.coeff at h
    split at h
    next v =>
      have e : E.row (R.ofAxis i) i ≠ 0 := fun n => h (by rw [n,zero_div])
      have q := E.one_grade a.grade neg_neg a.mono v.1 (g.atPin v.1) e
      exact ⟨q.le,ite_eq_right (fun y => y.2 (g.pin_eq v.1).symm)⟩
    · exact (h rfl).elim
  · intro i
    rw [Guide.pullRow,Guide.vec,dotProduct_sub,dotProduct_smul,dot_axis,dot_axis,smul_eq_mul]

end NR53.Skew.Hubs
