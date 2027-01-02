import NR53.Split
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! F.1–F.2. Each regular block separately gives a basis exchange.
No assertion about taking a union of these exchanges is used. -/
set_option autoImplicit false

namespace NR53.Blocks
open Finset Matrix Module
variable {F I K M E U : Type} [Field F] [Fintype I] [DecidableEq I] [DecidableEq K]
  [AddCommGroup M] [Module F M]

def block (A : Matrix I I F) (a : Ax I → K) (k : K) :
    Matrix ↥(rowSet a k) ↥(colSet a k) F := A.submatrix Subtype.val Subtype.val

/-- The submatrix for one color has independent columns even when empty. -/
theorem regular_block {A : Matrix I I F} {a : Ax I → K}
    (h : (mask A a).det ≠ 0) (k : K) :
    LinearIndependent F (block A a k).col := by
  have li := (Matrix.linearIndependent_cols_of_det_ne_zero h).comp
    (fun j : ↥(colSet a k) => j.val) Subtype.val_injective
  rw [Fintype.linearIndependent_iff] at li ⊢
  intro g hg
  apply li g
  funext i
  rw [Finset.sum_apply]
  by_cases hi : a (Sum.inl i) = k
  · let j : ↥(rowSet a k) := ⟨i,in_fiber.mpr hi⟩
    have e := congrFun hg j
    rw [Finset.sum_apply] at e
    refine Eq.trans (sum_congr rfl ?_) e
    intro t _
    have hc : a (Sum.inr t.val) = k := (in_fiber (a := a ∘ Sum.inr) (x := t.val)).mp t.property
    change g t * (if a (Sum.inl i) = a (Sum.inr t.val) then A i t.val else 0) =
      g t * A i t.val
    rw [ite_eq_left (hi.trans hc.symm)]
  · change _ = (0:F)
    apply sum_eq_zero
    intro t _
    have hc : a (Sum.inr t.val) = k := (in_fiber (a := a ∘ Sum.inr) (x := t.val)).mp t.property
    change g t * (if a (Sum.inl i) = a (Sum.inr t.val) then A i t.val else 0) = 0
    rw [ite_eq_right (by rw [hc]; exact hi),mul_zero]

noncomputable def coordinateProjection (b : Basis I F M) (R : Finset I) :
    M →ₗ[F] (↥R → F) where
  toFun x i := b.equivFun x i.val
  map_add' u v := by ext; simp only [map_add,Pi.add_apply]
  map_smul' c v := by ext; simp only [map_smul,Pi.smul_apply,RingHom.id_apply]

theorem project_away {b : Basis I F M} {R : Finset I} {i : I} (hi : i ∉ R) :
    coordinateProjection b R (b i) = 0 := by
  funext j
  change b.equivFun (b i) j.val = 0
  rw [Basis.equivFun_self,ite_eq_right (fun e : i = j.val => hi (e.symm ▸ j.property))]

/-- Independence for a sum of families follows by testing the second
family in a quotient that kills the first family. -/
theorem combine {J L N : Type} [Fintype J] [Fintype L] [AddCommGroup N] [Module F N]
    (f : M →ₗ[F] N) {x : J → M} {y : L → M} (hx : LinearIndependent F x)
    (killed : ∀ j, f (x j) = 0) (hy : LinearIndependent F (f ∘ y)) :
    LinearIndependent F (Sum.elim x y) := by
  rw [Fintype.linearIndependent_iff] at hx hy ⊢
  intro c hc
  rw [Fintype.sum_sum_type] at hc
  simp only [Sum.elim_inl,Sum.elim_inr] at hc
  have e := congrArg f hc
  simp only [map_add,map_sum,map_smul,killed,smul_zero,sum_const_zero,zero_add,map_zero] at e
  have h₂ := hy (c ∘ Sum.inr) e
  have hzero : ∀ j, c (Sum.inr j) = 0 := h₂
  simp only [hzero,zero_smul,sum_const_zero,add_zero] at hc
  exact fun j => Sum.rec (motive := fun i => c i = 0) (hx (c ∘ Sum.inl) hc) h₂ j

def mixed (x y : I → M) (a : Ax I → K) (k : K) :
    (↥(rowSet a k)ᶜ ⊕ ↥(colSet a k)) → M :=
  Sum.elim (x ∘ Subtype.val) (y ∘ Subtype.val)

theorem exchange_single (b : Basis I F M) (y : I → M) {a : Ax I → K}
    (h : (mask (b.toMatrix y) a).det ≠ 0) (k : K) :
    LinearIndependent F (mixed b y a k) := by
  apply combine (coordinateProjection b (rowSet a k))
    (b.linearIndependent.comp _ Subtype.val_injective)
  · intro j
    exact project_away (mem_compl.mp j.property)
  · exact regular_block h k

theorem coords_det (b : Basis I F M) {y : I → M} (h : LinearIndependent F y) :
    (b.toMatrix y).det ≠ 0 := by
  have li : LinearIndependent F (b.toMatrix y).col :=
    h.map' b.equivFun.toLinearMap (LinearMap.ker_eq_bot.mpr b.equivFun.injective)
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_cols_iff_isUnit.mp li)).ne_zero

theorem split_exchange [Fintype E] [Fintype U] (b : Basis I F M)
    {y : I → M} (h : LinearIndependent F y) (P : Layout I E U) :
    ∃ a : Ax I → Label (Ax I),
      (∀ e, a (P (Sum.inl (e,false))) = a (P (Sum.inl (e,true)))) ∧
      (∀ k, (rowSet a k).card = (colSet a k).card) ∧
      (∀ k, (singleSet P a k).card = 0 ∨ (singleSet P a k).card = 2) ∧
      (∀ k, LinearIndependent F (mixed b y a k)) := by
  obtain ⟨a,hm,hp,he,hs⟩ := refine_matrix _ P (coords_det b h)
  exact ⟨a,hp,he,hs,exchange_single b y hm⟩

end NR53.Blocks
