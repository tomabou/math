import NR53.Panels

/-! P.8. The upper bound for the span of odd responses on a
fixed set of selected coordinates. No regularity assumption on any
diagonal or off-diagonal block is required. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Panels
open Matrix Finset Classical
variable {F I G : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype G]
  {A : Matrix I I F} {c z : I → F} (P : Panels F I G)

theorem upper (a : Alt A) (even : P.EvenGroups)
    (s : ∀ g x, P.Local g x → c ⬝ᵥ x = 0)
    (e : ∀ g, P.eqn g ≠ 0 → ∀ x, P.Local g x → z ⬝ᵥ x = 0)
    (u : ∀ g, P.eqn g ≠ 0 → ∀ l, g ≠ l → ∀ x, P.Local g x → ∀ y, P.Local l y →
      x ⬝ᵥ A *ᵥ y = 0) :
    ¬Test A c z 0 := by
  choose r n loc same using P.radical a even
  let R := Matrix.of r
  have sur : Function.Surjective R.mulVec := by
    apply row_surj
    intro g
    obtain ⟨i,p⟩ := dot_separates (n g)
    have h : P.group i = g.val := by by_contra w; exact p ((loc g).1 i w)
    exact ⟨i,p,fun l b => (loc l).1 i (fun q => b (Subtype.ext (q.symm.trans h)))⟩
  apply no_test P.N R sur
  · ext g
    exact (dotProduct_comm _ _).trans (s _ _ (loc g))
  · ext g
    exact (dotProduct_comm _ _).trans (e _ g.2 _ (loc g))
  intro y m
  rw [← P.sum_proj y,dotProduct_sum,mulVec_sum,mulVec_sum]
  refine ⟨sum_eq_zero fun i _ => s _ _ (P.local_proj m i),?_⟩
  apply sum_eq_zero
  intro j _
  ext g
  by_cases h : g.val = j
  · subst j
    exact same g _ (P.local_proj m _)
  · exact u _ g.2 _ h _ (loc g) _ (P.local_proj m _)

end NR53.Skew.Panels
