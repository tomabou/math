import NR53.ReadTest
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Scalar extension preserves regularity. Alternation requires a
separate diagonal condition in characteristic two. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew
open Matrix Finset
variable {F I K : Type} [Field F] [Field K] [Fintype I]
  {A : Matrix I I F}

theorem alt_of_entries (e : ∀ i, A i i = 0) (m : ∀ i j, A i j = -A j i) : Alt A := by
  classical
  intro x
  suffices ∀ S : Finset I, ∑ i ∈ S, ∑ j ∈ S, x i * (A i j * x j) = 0 by
    simpa only [dotProduct,mulVec,Finset.mul_sum] using this univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S h ih =>
    simp only [sum_insert h,e,zero_mul,mul_zero,zero_add,sum_add_distrib,ih,add_zero]
    rw [← sum_add_distrib]
    apply sum_eq_zero
    intro j _
    rw [m i j]
    ring

variable (φ : F →+* K)

theorem Alt.extend_field (a : Alt A) : Alt (A.map φ) := by
  refine alt_of_entries (fun i => by simp [a.diagonal]) ?_
  intro i j
  rw [Matrix.map_apply,Matrix.map_apply,a.entry,map_neg]

theorem regular_map : Regular (A.map φ) ↔ Regular A := by
  classical
  rw [regular_iff,regular_iff,isUnit_iff_isUnit_det,isUnit_iff_isUnit_det,
    ← φ.mapMatrix_apply,← φ.map_det,isUnit_iff_ne_zero,isUnit_iff_ne_zero,map_ne_zero_iff _ φ.injective]

omit [Fintype I] in
theorem border_map (A : Matrix I I F) (c : I → F) :
    (border A c).map φ = border (A.map φ) (φ ∘ c) := by
  ext (_|i) (_|j) <;> simp [border]

omit [Fintype I] in
theorem cons_map (a : F) (c : I → F) : φ ∘ cons a c = cons (φ a) (φ ∘ c) := by
  ext (_|i) <;> rfl

theorem test_map {c z : I → F} {a : F} :
    Test (A.map φ) (φ ∘ c) (φ ∘ z) (φ a) ↔ Test A c z a := by
  rw [Test,Test,← cons_map,← border_map,← border_map,regular_map]

theorem dual_separates {V : Type} [AddCommGroup V] [Module F V] {x : V}
    (h : ∀ p : V →ₗ[F] F, p x = 0) : x = 0 := by
  by_contra e
  obtain ⟨p,hp,_⟩ := Submodule.exists_le_ker_of_notMem
    (p := (⊥ : Submodule F V)) (v := x) e
  exact hp (h p)

variable [DecidableEq I]
theorem dot_form (p : (I → F) →ₗ[F] F) (x : I → F) :
    (fun i => p (axis F i)) ⬝ᵥ x = p x := by
  have v : ∑ i, x i • axis F i = x := by
    ext i
    simp [axis,Pi.single_apply]
  have m := congrArg p v
  rw [map_sum] at m
  simpa only [map_smul,smul_eq_mul,mul_comm,dotProduct] using m

theorem submodule_test {W : Submodule F (I → F)} {x : I → F}
    (h : ∀ z : I → F, (∀ y ∈ W, z ⬝ᵥ y = 0) → z ⬝ᵥ x = 0) : x ∈ W := by
  by_contra e
  obtain ⟨p,hp,m⟩ := Submodule.exists_le_ker_of_notMem e
  rw [← dot_form] at hp
  exact hp (h _ (fun y hy => (dot_form p y).trans (m hy)))

end NR53.Skew
