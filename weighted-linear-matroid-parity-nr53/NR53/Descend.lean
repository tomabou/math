import NR53.LiftRow

/-! Full hyperplanes, one-dimensional pivots and zero components
over the base field. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical
variable {F K I U H : Type} [Field F] [Field K] [Algebra F K] [Fintype I]
  [DecidableEq I] [Fintype U] {D : Family F I U} {R : Hubs D H}
  {s : U → F} {k : H} {x : I → F}

theorem Line.vanish (h : R.Line s k x) (i : I)
    (e : i ≠ R.hub k ∨ R.Silent s k) : x i = 0 := by
  rcases e with u|a
  · obtain ⟨b,rfl⟩ := h.1
    simp [axis,u]
  · rw [h.2 a]; rfl

theorem line_of_vanish (h : ∀ i, i ≠ R.hub k ∨ R.Silent s k → x i = 0) :
    R.Line s k x := by
  refine ⟨⟨x (R.hub k),?_⟩,fun a => funext fun i => h i (Or.inr a)⟩
  ext i
  by_cases e : i = R.hub k
  · simp [e,axis]
  · simp [h i (Or.inl e),e,axis]

variable [Infinite K] {t : U → K} (g : (D.over K).Generic t)
include g

theorem target_over :
    x ∈ R.W univ D.c ↔ (R.over K).Target t (algebraMap F K ∘ x) :=
  (R.W_over K univ D.c x).symm.trans ((R.over K).exact_space g)

theorem descend :
    x ∈ R.W univ D.c ↔
      (∀ k, (R.over K).Full t k → R.lineRow t k ⬝ᵥ x = 0) ∧
      (∀ i, ¬(R.over K).Full t (R.ofAxis i) →
        i ≠ R.hub (R.ofAxis i) ∨ (R.over K).Silent t (R.ofAxis i) → x i = 0) := by
  rw [target_over g]
  constructor
  · intro a
    refine ⟨fun _ b => (line_test_iff g b x).mpr (a.1 _ b),?_⟩
    intro i b v
    have h := (a.2 _ b).vanish i v
    have m : (R.over K).Linked t (R.ofAxis i) ((R.over K).ofAxis i) := .refl _
    rw [cut,ite_eq_left m] at h
    exact (map_eq_zero_iff _ (algebraMap F K).injective).mp h
  · rintro ⟨a,d⟩
    refine ⟨fun _ b => (line_test_iff g b x).mp (a _ b),?_⟩
    intro j b
    apply line_of_vanish
    intro i h
    rw [cut]
    split
    next e =>
      have v : j = R.ofAxis i := e.locked g b
      subst j
      rw [Function.comp_apply,d i b h,map_zero]
    · rfl

theorem local_descend (b : (R.over K).Full t k) :
    x ∈ R.W ((R.over K).group t k) (R.lineRow t k) ↔
      (∀ i, ¬(R.over K).Linked t k (R.ofAxis i) → x i = 0) ∧
      R.lineRow t k ⬝ᵥ x = 0 := by
  rw [← R.W_over K]
  obtain ⟨a,p,e⟩ := line_factor g b
  have v : (R.over K).cut t k (algebraMap F K ∘ R.lineRow t k) =
      a • (R.over K).cut t k ((R.over K).normal t k) := (R.line_here t k).eq.trans e
  rw [W_scale p v rfl,line_test_iff g b]
  constructor
  · intro h
    obtain ⟨q,u⟩ := local_space h
    rw [q.eq]
    exact ⟨fun i m => (map_eq_zero_iff _ (algebraMap F K).injective).mp (q _ m),u⟩
  · rintro ⟨p,q⟩
    have h : (R.over K).Here t k (algebraMap F K ∘ x) :=
      fun i m => by rw [Function.comp_apply,p _ m,map_zero]
    rw [h.eq] at q
    exact local_generate g b h q

theorem separate_over (b : (R.over K).Full t k) (p : x ∈ R.W univ D.c)
    (a : ∀ i, (R.over K).Linked t k (R.ofAxis i) → x i = 0)
    {z : I → F} (h : ∀ i, ¬(R.over K).Linked t k (R.ofAxis i) → z i = 0)
    (q : R.lineRow t k ⬝ᵥ z = 0) : z ⬝ᵥ D.B *ᵥ x = 0 := by
  let φ := algebraMap F K
  have u : (R.over K).Here t k (φ ∘ z) := fun i e => by rw [Function.comp_apply,h _ e,map_zero]
  rw [line_test_iff g b,u.eq] at q
  have m := ((target_over g).mp p).separate g b
    (fun i e => by rw [Function.comp_apply,a _ e,map_zero]) u q
  apply (map_eq_zero_iff φ φ.injective).mp
  rw [φ.map_dotProduct,show φ ∘ (D.B *ᵥ x) = _ from funext (φ.map_mulVec D.B x)]
  exact m

end NR53.Skew.Hubs
