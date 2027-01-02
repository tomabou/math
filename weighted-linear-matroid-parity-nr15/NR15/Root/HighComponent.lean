import NR15.Root.HighGrade

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Paint
open Matrix NR53.Skew NR53.Skew.Hubs
variable {F I C U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {γ : I → C}
  {E : R.Resolution} {g : Guide E} {k : H} {i j : I}

theorem Constant.uniform (h : Constant R γ) (b : E.full k) (p : E.row k i ≠ 0)
    (v : E.row k j ≠ 0) : γ i = γ j := by
  by_contra n
  have s := (E.inside b _).mpr ⟨E.diff_on (E.atom p) (E.atom v),E.diff_orth k i j⟩
  have a := h.protect s (γ j)
  rw [Resolution.diff,dotProduct_sub,dotProduct_smul,dotProduct_smul,dot_axis,dot_axis,
    smul_eq_mul,smul_eq_mul] at a
  simp [slice,n,p,v] at a

theorem Constant.onFull (h : Constant R γ) (b : E.full k) (p : E.together k (R.ofAxis j))
    (u : E.row k i ≠ 0) : γ i = γ j := by
  by_contra v
  have w : ∀ z, γ z = γ j → E.row k z = 0 :=
    fun z q => by by_contra t; exact v ((h.uniform b u t).trans q)
  have s : axis F j ∈ R.W (univ.filter (fun m => E.together k (R.tag m))) (E.row k) := by
    rw [E.inside b]
    refine ⟨?_,by rw [dot_axis];exact w _ rfl⟩
    intro m a
    have t : m ≠ j := by rintro rfl;exact a p
    simp [axis,t]
  have m := h.silent s j w
  simp [axis] at m

theorem Constant.shared (h : Constant R γ) (a : E.together (R.ofAxis i) (R.ofAxis j)) :
    γ i = γ j := by
  by_cases b : E.full (R.ofAxis i)
  · obtain ⟨z,q⟩ := Function.ne_iff.mp (E.nonzero b)
    exact (h.onFull b (E.eqv.refl _) q).symm.trans (h.onFull b a q)
  exact h.block _ _ (E.singleton a b)

theorem Constant.live (h : Constant R γ) (g : Guide E) (e : ¬E.dark (R.ofAxis i)) :
    ∃ j, D.c j ≠ 0 ∧ γ j = γ i := by
  by_contra! v
  have m {x : I → F} (a : x ∈ R.W univ D.c) {j : I} (d : R.ofAxis j = R.ofAxis i) : x j = 0 :=
    h.silent a j (fun z t => by by_contra f; exact v z f (t.trans (h.block _ _ d)))
  by_cases u : E.full (R.ofAxis i)
  · obtain ⟨a,k⟩ := R.exists_tip (R.ofAxis i)
    have f (j : I) (o : R.ofAxis j = R.ofAxis i) : j = g.point j := by
      by_contra t
      have y : g.active j := by simp only [Guide.active,o,u,ite_true];exact t
      have q := m (g.member y) o
      simp [Guide.vec,axis,t] at q
    have q := f (R.tip a) k
    have l := f (R.hub (R.ofAxis i)) (R.own _)
    apply R.diff a
    rw [k]
    rw [Guide.point,k] at q
    rw [Guide.point,R.own] at l
    exact q.trans l.symm
  have y := m (E.pivot_member u e) (R.own _)
  simp [axis] at y

end Paint
end NR15.Root.High
