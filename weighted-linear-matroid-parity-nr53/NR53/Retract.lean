import NR53.Scalars

/-! A test row over the extension that annihilates every response
still annihilates them after application of any base-linear functional.
We need linearity on just the last row, even on singular selections. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew
open Matrix Finset
variable {F I K : Type} [Field F] [Field K] [Algebra F K] [Fintype I]
  {A : Matrix I I F} {c : I → F} {z : I → K}

theorem project_dot (p : K →ₗ[F] F) (z : I → K) (x : I → F) :
    p (z ⬝ᵥ (algebraMap F K ∘ x)) = (p ∘ z) ⬝ᵥ x := by
  rw [dotProduct_comm,dotProduct,map_sum,dotProduct_comm (p ∘ z),dotProduct]
  apply sum_congr rfl
  intro i _
  rw [Function.comp_apply,← Algebra.smul_def,map_smul]; rfl

theorem lift_border (a : Alt A) (p : K →ₗ[F] F) (h : Regular (border A (p ∘ z))) :
    Regular (border (A.map (algebraMap F K)) z) := by
  let φ := algebraMap F K
  obtain ⟨u,k,d⟩ := (border_iff a).mp h
  have m := (regular_map φ).mpr h
  rw [border_map] at m
  obtain ⟨v,l,_⟩ := m.line (a.extend_field φ)
  have t : A.map φ *ᵥ (φ ∘ u) = 0 := by
    ext i
    rw [← φ.map_mulVec,k.kill,Pi.zero_apply,map_zero,Pi.zero_apply]
  apply (l.test (a.extend_field φ)).mpr
  intro e
  obtain ⟨b,r⟩ := l.gen _ t
  apply d
  rw [← project_dot,show algebraMap F K ∘ u = b • v from r,dotProduct_smul,e,smul_zero,map_zero]

theorem lift_test (a : Alt A) (p : K →ₗ[F] F) (h : Test A c (p ∘ z) 0) :
    Test (A.map (algebraMap F K)) (algebraMap F K ∘ c) z 0 := by
  apply show Regular (border ((border A c).map (algebraMap F K)) (cons 0 z)) →
      Test (A.map (algebraMap F K)) (algebraMap F K ∘ c) z 0 by
    rw [border_map]; exact id
  apply lift_border (a.border _) p
  have q : p ∘ cons 0 z = cons 0 (p ∘ z) := by
    ext (_|i) <;> simp
  rw [q]; exact h

omit [Algebra F K] [Fintype I] in
theorem map_biv (φ : F →+* K) (u v : I → F) :
    (biv u v).map φ = biv (φ ∘ u) (φ ∘ v) := by
  ext i j
  simp [biv,vecMulVec]

variable {U H : Type} [DecidableEq I] {D : Family F I U}
variable (K) in
def Family.over (D : Family F I U) : Family K I U where
  B := D.B.map (algebraMap F K)
  c := algebraMap F K ∘ D.c
  J := fun i => (D.J i).map (algebraMap F K)
  form := D.form.extend_field _
  dir := by
    intro i
    obtain ⟨u,v,h⟩ := D.dir i
    exact ⟨_,_,by rw [h,map_biv]⟩

variable (K) in
def Hubs.over (R : Hubs D H) : Hubs (D.over K) H where
  ofAxis := R.ofAxis
  hub := R.hub
  tip := R.tip
  own := R.own
  diff := R.diff
  cover := R.cover
  exists_tip := R.exists_tip
  direction := by
    intro i
    have e (x : I) : algebraMap F K ∘ axis F x = axis K x := by
      ext j
      simp [axis,Pi.single_apply,apply_ite (algebraMap F K)]
    change (D.J i).map _ = _
    rw [R.direction,map_biv,e,e]

end NR53.Skew
