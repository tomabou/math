import NR15.Tier.SxTransfer
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Petal
open NR53 Matrix Finset Classical Skew Skew.Hubs
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {x v : I → F} {i j k l h : I} {r : H} {a b : F} {color : I → Bool}


theorem active_test (g : Guide E) (u : x ∈ R.W univ D.c)
    (q : ∀ j, g.active j → v ⬝ᵥ g.vec j = 0) : v ⬝ᵥ x = 0 := by
  let P : I → Prop := fun k => ∃ r, g.pin r = k ∧ ¬E.dark r
  have z : g.Closed P := by
    refine ⟨?_,fun i h => ⟨_,rfl,fun y => h (g.silence (.inr y))⟩,?_⟩
    · rintro k ⟨r,a,h⟩ y
      have := E.singleton (g.group.mp a.symm) (E.inactive y)
      exact h (this ▸ y)
    intro i b _ j _ h
    refine ⟨_,rfl,fun y => h ?_⟩
    rw [D.form.skew,g.dark b y,neg_zero]
  apply z.certificate.test u
  intro k a y m
  exact g.active_span m.1 (m.2 a) (fun i _ b => q i b)

theorem Twin.test (t : Twin R i j) (g : Guide E)
    (w : a * D.c i + b * D.c j = 0)
    (m : ∀ k, g.active k → a * (D.B *ᵥ g.vec k) i + b * (D.B *ᵥ g.vec k) j = 0)
    (u : x ∈ R.W univ D.c) : a * x j - b * x i = 0 := by
  apply t.detect w _ u
  have h (y : I → F) : a * (D.B *ᵥ y) i + b * (D.B *ᵥ y) j =
      (a • D.B i + b • D.B j) ⬝ᵥ y := by
    rw [add_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul];rfl
  intro y e
  rw [h]
  exact active_test g e (fun k t => by rw [← h];exact m k t)

theorem incoming (g : Guide E) (u : g.active i)
    (f : E.full (R.ofAxis i)) :
    D.c (g.point i) ≠ 0 ∨
      ∃ j, g.active j ∧ g.point i ≠ g.point j ∧ (D.B *ᵥ g.vec j) (g.point i) ≠ 0 := by
  by_contra! q
  let P : I → Prop := fun k => k ≠ g.point i ∧ ∃ r, g.pin r = k ∧ ¬E.dark r
  have y (j) (e : g.point j = g.point i) : E.full (R.ofAxis j) :=
    (E.same (g.group.mp e.symm)).mp f
  have d (j) (e : g.point j = g.point i) (b : ¬g.active j) : j = g.point i := by
    rw [Guide.active,ite_eq_left (y j e)] at b
    exact (not_not.mp b).trans e
  have z : g.Closed P := by
    constructor
    · rintro k ⟨_,r,a,h⟩ y
      exact h ((E.singleton (g.group.mp a.symm) (E.inactive y)) ▸ y)
    · intro j m
      refine ⟨fun e => m ?_,_,rfl,fun v => m (g.silence (.inr v))⟩
      by_cases b : g.active j
      · exact g.silence (.inl b)
      rw [d j e b,Guide.point,g.vector_pin f,dot_axis]
      exact q.1
    intro k a h j w m
    refine ⟨fun e => m ?_,_,rfl,fun b => m ?_⟩
    · by_cases b : g.active j
      · exact g.clear b a w.symm
      rw [d j e b,Guide.point,g.vector_pin f,axis_dot]
      exact q.2 k a h.1.symm
    rw [D.form.skew,g.dark a b,neg_zero]
  exact (z.reaches u).1 rfl

end NR15.Petal
