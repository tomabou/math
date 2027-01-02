import NR15.Tier.PivotSet

/-!
Static condensation. The inverse has the ambient dimension. This
retains the original positions, even for an empty pivot set.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Stream
open NR53 NR53.Skew Matrix Finset
variable {I F : Type} [Field F] [Fintype I] [DecidableEq I]
  {A : Matrix I I F} {c p s : Finset I} {x y : I → F}

def keep (A : Matrix I I F) (p : Finset I) : Matrix I I F :=
  Matrix.of (fun i j => if i ∈ p then A i j else 0)

def filled (A : Matrix I I F) (p : Finset I) : Matrix I I F :=
  Matrix.of (fun i j => if i ∈ p then A i j else if i = j then 1 else 0)

def lift (A : Matrix I I F) (p : Finset I) : Matrix I I F :=
  1 - (filled A p)⁻¹ * keep A p

def residual (A : Matrix I I F) (p : Finset I) := A * lift A p

def remove (F : Type) [Field F] (p : Finset I) : (I → F) →ₗ[F] I → F where
  toFun x i := if i ∈ p then 0 else x i
  map_add' _ _ := by ext; simp; split <;> simp
  map_smul' _ _ := by ext; simp

theorem filled_inside (A : Matrix I I F) (x : I → F) {i : I} (hi : i ∈ p) :
    (filled A p *ᵥ x) i = (A *ᵥ x) i := by
  apply sum_congr rfl
  intro j _
  simp [filled,hi]

theorem filled_outside (A : Matrix I I F) (x : I → F) {i : I} (hi : i ∉ p) :
    (filled A p *ᵥ x) i = x i := by
  simpa only [one_mulVec] using
    (show (filled A p *ᵥ x) i = ((1 : Matrix I I F) *ᵥ x) i by
      apply sum_congr rfl
      intro j _
      simp [filled,hi,Matrix.one_apply])

theorem keep_apply (A : Matrix I I F) (x : I → F) (p : Finset I) (i : I) :
    (keep A p *ᵥ x) i = if i ∈ p then (A *ᵥ x) i else 0 := by
  by_cases t : i ∈ p
  · rw [ite_eq_left t]
    apply sum_congr rfl
    intro j _
    simp [keep,t]
  · simp [keep,t,mulVec,dotProduct]

theorem Pivots.regular (h : Pivots A c p) : Regular (filled A p) := by
  intro x e
  exact h.vanish ⟨fun i n => (filled_outside A x n).symm.trans (congrFun e i),
    fun i t => (filled_inside A x t).symm.trans (congrFun e i)⟩

theorem Pivots.extend (h : Pivots A c p) (x : I → F) :
    (∀ i ∉ p, (lift A p *ᵥ x) i = x i) ∧ ∀ i ∈ p, (residual A p *ᵥ x) i = 0 := by
  have w : filled A p *ᵥ (lift A p *ᵥ x) = filled A p *ᵥ x - keep A p *ᵥ x := by
    rw [lift,sub_mulVec,one_mulVec,mulVec_sub,mulVec_mulVec,
      ← Matrix.mul_assoc,Matrix.mul_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).mp (regular_iff.mp h.regular)),one_mul]
  constructor
  · intro i t
    simpa only [Pi.sub_apply,filled_outside _ _ t,keep_apply,ite_eq_right t,sub_zero] using congrFun w i
  · intro i t
    rw [residual,← mulVec_mulVec]
    simpa only [Pi.sub_apply,filled_inside _ _ t,keep_apply,ite_eq_left t,sub_self] using congrFun w i

theorem Pivots.unique (h : Pivots A c p) (x y : I → F)
    (e : ∀ i ∉ p, x i = y i) (z : ∀ i ∈ p, (A *ᵥ y) i = 0) :
    lift A p *ᵥ x = y := by
  apply sub_eq_zero.mp
  apply h.vanish
  refine ⟨fun i n => sub_eq_zero.mpr (((h.extend x).1 i n).trans (e i n)),?_⟩
  intro i hi
  rw [mulVec_sub,Pi.sub_apply,mulVec_mulVec]
  exact sub_eq_zero.mpr (((h.extend x).2 i hi).trans (z i hi).symm)

theorem Pivots.residual_alt (h : Pivots A c p) : Alt (residual A p) := by
  intro x
  let y := lift A p *ᵥ x
  have e : x ⬝ᵥ residual A p *ᵥ x = y ⬝ᵥ residual A p *ᵥ x := by
    apply sum_congr rfl
    intro i _
    by_cases t : i ∈ p
    · rw [(h.extend x).2 _ t,mul_zero,mul_zero]
    · rw [show y i = x i from (h.extend x).1 _ t]
  rw [e,residual,← mulVec_mulVec]
  exact h.alt y

theorem Pivots.static_zero (h : Pivots A c p) (u : ∀ i ∉ c, x i = 0) :
    ∀ i ∈ c, (residual A p *ᵥ x) i = 0 := by
  rw [residual,← mulVec_mulVec]
  apply h.complete
  · exact fun i n => ((h.extend x).1 i (fun g => n (h.sub g))).trans (u i n)
  · rw [mulVec_mulVec]
    exact (h.extend x).2

end NR15.Tier.Stream
