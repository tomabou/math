import NR53.Exchange

/-! Alternating matrices throughout P.3--P.26. In characteristic two
a condition on the transpose alone would not suffice. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew
open Matrix Finset
variable {F I J : Type} [Field F] [Fintype I] [Fintype J]
  {A B : Matrix I I F}

def Regular (A : Matrix I I F) : Prop := ∀ x, A *ᵥ x = 0 → x = 0
def Alt (A : Matrix I I F) : Prop := ∀ x, x ⬝ᵥ A *ᵥ x = 0

theorem Regular.inject (h : Regular A) : Function.Injective A.mulVec := by
  intro x y q
  exact sub_eq_zero.mp (h _ (by rw [mulVec_sub,q,sub_self]))

theorem regular_iff [DecidableEq I] : Regular A ↔ IsUnit A := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  exact ⟨Regular.inject,fun h x e => h (by rw [e,mulVec_zero])⟩

theorem Regular.surj (h : Regular A) : Function.Surjective A.mulVec := by
  classical
  intro x
  exact ⟨A⁻¹ *ᵥ x,by rw [mulVec_mulVec,Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (regular_iff.mp h)),one_mulVec]⟩

theorem singular_iff : ¬ Regular A ↔ ∃ x, A *ᵥ x = 0 ∧ x ≠ 0 := by
  simp only [Regular,not_forall,exists_prop]

theorem dual_eq {x y : I → F} (h : ∀ z, z ⬝ᵥ x = z ⬝ᵥ y) : x = y := by
  classical
  ext i
  simpa only [single_dotProduct,one_mul] using h (Pi.single i 1)

theorem dual_zero {x : I → F} (h : ∀ z, z ⬝ᵥ x = 0) : x = 0 :=
  dual_eq (by intro z; rw [dotProduct_zero,h])

theorem Alt.skew (h : Alt A) (x y : I → F) :
    x ⬝ᵥ A *ᵥ y = -(y ⬝ᵥ A *ᵥ x) := by
  have q := h (x+y)
  rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,
    h x,h y,zero_add,add_zero] at q
  exact eq_neg_of_add_eq_zero_left q

theorem Alt.transpose (h : Alt A) : Aᵀ = -A := by
  apply Matrix.mulVec_injective
  funext x
  apply dual_eq
  intro y
  rw [dotProduct_transpose_mulVec,neg_mulVec,dotProduct_neg,h.skew]

theorem Alt.annihilate (h : Alt A) {x} (q : A *ᵥ x = 0) (y) : x ⬝ᵥ A *ᵥ y = 0 :=
  by rw [h.skew,q,dotProduct_zero,neg_zero]

theorem Alt.zero : Alt (0 : Matrix I I F) :=
  fun _ => by rw [Matrix.zero_mulVec,dotProduct_zero]

theorem Alt.add (h : Alt A) (g : Alt B) : Alt (A+B) :=
  fun x => by rw [add_mulVec,dotProduct_add,h x,g x,add_zero]

theorem Alt.smul (h : Alt A) (t : F) : Alt (t • A) :=
  fun x => by rw [smul_mulVec,dotProduct_smul,h x,smul_zero]

theorem Alt.congruence (h : Alt A) (L : Matrix I J F) : Alt (Lᵀ*A*L) := by
  intro x
  rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_transpose_mulVec,
    dotProduct_comm,h _]

theorem Alt.diagonal (h : Alt A) (i : I) : A i i = 0 := by
  classical
  have q := h (Pi.single i 1)
  rw [single_dotProduct,one_mul,mulVec_single] at q
  simpa using q

theorem Alt.entry (h : Alt A) (i j : I) : A i j = -A j i :=
  congrArg (fun B : Matrix I I F => B j i) h.transpose

end NR53.Skew
