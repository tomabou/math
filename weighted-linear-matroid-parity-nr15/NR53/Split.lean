import NR53.Blocks
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.BigOperators

/-! F.1, determinant version. Rows and columns have distinct tags, including
when the two copies of the index type coincide. A prescribed pair may have
one endpoint of each kind. -/
set_option autoImplicit false

namespace NR53.Blocks
open Finset Matrix Equiv
variable {I E U F : Type} [Fintype I] [DecidableEq I] [Fintype E]

abbrev Ax (I : Type) := I ⊕ I
abbrev Layout (I E U : Type) := (E × Bool) ⊕ U ≃ Ax I

def src (P : Layout I E U) (σ : Perm I) : I ⊕ E → Ax I :=
  Sum.elim (fun i => Sum.inl (σ i)) (fun e => P (Sum.inl (e,false)))

def tgt (P : Layout I E U) : I ⊕ E → Ax I :=
  Sum.elim Sum.inr (fun e => P (Sum.inl (e,true)))

def systems (P : Layout I E U) (σ : Perm I) := cuts (src P σ) (tgt P)

def color (P : Layout I E U) (σ : Perm I) : Ax I → Label (Ax I) :=
  tag (systems P σ)

theorem pair_color (P : Layout I E U) (σ : Perm I) (e : E) :
    color P σ (P (Sum.inl (e,false))) = color P σ (P (Sum.inl (e,true))) :=
  tag_edge (src P σ) (tgt P) (Sum.inr e)

theorem term_color (P : Layout I E U) (σ : Perm I) (i : I) :
    color P σ (Sum.inl (σ i)) = color P σ (Sum.inr i) :=
  tag_edge (src P σ) (tgt P) (Sum.inl i)

theorem respects_iff (P : Layout I E U) (σ τ : Perm I) :
    (∀ i, color P σ (Sum.inl (τ i)) = color P σ (Sum.inr i)) ↔
      systems P σ ⊆ systems P τ := by
  constructor
  · intro h c hc
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rintro (i|e)
    · exact tag_eq_iff.mp (h i) c hc
    · exact (mem_filter.mp hc).2 (Sum.inr e)
  · intro h i
    exact tag_eq_iff.mpr (fun _ hc => (mem_filter.mp (h hc)).2 (Sum.inl i))

variable {K : Type} [DecidableEq K]

def fiber {X : Type} [Fintype X] (a : X → K) (k : K) : Finset X :=
  univ.filter (fun x => a x = k)

@[simp] theorem in_fiber {X : Type} [Fintype X] {a : X → K} {k : K} {x : X} :
    x ∈ fiber a k ↔ a x = k := by simp [fiber]

def rowSet (a : Ax I → K) (k : K) := fiber (a ∘ Sum.inl) k
def colSet (a : Ax I → K) (k : K) := fiber (a ∘ Sum.inr) k

def pairSet (P : Layout I E U) (a : Ax I → K) (k : K) :=
  fiber (fun e => a (P (Sum.inl (e,false)))) k

variable [Fintype U]

def singleSet (P : Layout I E U) (a : Ax I → K) (k : K) :=
  fiber (fun u => a (P (Sum.inr u))) k

omit [Fintype U] in
theorem balanced (P : Layout I E U) (σ : Perm I) (k : Label (Ax I)) :
    (rowSet (color P σ) k).card = (colSet (color P σ) k).card := by
  simp only [rowSet,colSet,fiber,card_filter,Function.comp_apply]
  rw [← Equiv.sum_comp σ (fun i => if color P σ (Sum.inl i) = k then (1:ℕ) else 0)]
  simp only [term_color]

omit [DecidableEq I] in
theorem count_sides (a : Ax I → K) (k : K) :
    (fiber a k).card = (rowSet a k).card + (colSet a k).card := by
  simp only [rowSet,colSet,fiber,card_filter,Fintype.sum_sum_type,Function.comp_apply]

omit [DecidableEq I] in
theorem count_axes (P : Layout I E U) (a : Ax I → K) (k : K)
    (h : ∀ e, a (P (Sum.inl (e,false))) = a (P (Sum.inl (e,true)))) :
    (fiber a k).card = 2 * (pairSet P a k).card + (singleSet P a k).card := by
  simp only [pairSet,singleSet,fiber,card_filter]
  rw [← P.sum_comp (fun x => if a x = k then (1:ℕ) else 0),
    Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,← h,sum_add_distrib,two_mul]

omit [Fintype U] [DecidableEq I] in
theorem count_edges (P : Layout I E U) (σ : Perm I) (a : Ax I → K) (k : K) :
    (fiber (a ∘ src P σ) k).card = (rowSet a k).card + (pairSet P a k).card := by
  simp only [pairSet,rowSet,fiber,card_filter,Fintype.sum_sum_type]
  exact congrArg₂ Nat.add (Equiv.sum_comp σ (fun i => if a (Sum.inl i) = k then (1:ℕ) else 0)) rfl

theorem zero_or_two (P : Layout I E U) (σ : Perm I) (k : Label (Ax I)) :
    (singleSet P (color P σ) k).card = 0 ∨ (singleSet P (color P σ) k).card = 2 := by
  have edges : (fiber (color P σ) k).card ≤
      (fiber (color P σ ∘ src P σ) k).card + 1 := vertex_bound _ _ k
  rw [count_edges] at edges
  have hl := balanced P σ k
  have hn := count_sides (color P σ) k
  have hp := count_axes P (color P σ) k (pair_color P σ)
  omega

variable [Field F]

def mask (A : Matrix I I F) (a : Ax I → K) : Matrix I I F :=
  Matrix.of fun i j => if a (Sum.inl i) = a (Sum.inr j) then A i j else 0

def term (A : Matrix I I F) (τ : Perm I) : F := Perm.sign τ • ∏ i, A (τ i) i

omit [Fintype U] in
theorem det_mask (A : Matrix I I F) (P : Layout I E U) (σ : Perm I) :
    (mask A (color P σ)).det = ∑ τ with systems P σ ⊆ systems P τ, term A τ := by
  rw [det_apply,sum_filter]
  apply sum_congr rfl
  intro τ _
  simp only [mask,Matrix.of_apply,Fintype.prod_ite_zero,respects_iff,term]
  split <;> simp

/-- All cross-block entries are erased simultaneously. This is stronger
than finding a single nonzero term of the determinant expansion. -/
theorem refine_matrix (A : Matrix I I F) (P : Layout I E U) (h : A.det ≠ 0) :
    ∃ a : Ax I → Label (Ax I),
      (mask A a).det ≠ 0 ∧
      (∀ e, a (P (Sum.inl (e,false))) = a (P (Sum.inl (e,true)))) ∧
      (∀ k, (rowSet a k).card = (colSet a k).card) ∧
      (∀ k, (singleSet P a k).card = 0 ∨ (singleSet P a k).card = 2) := by
  obtain ⟨σ,hn⟩ := maximal_group (systems P) (term A) (by rwa [← show A.det = ∑ i, term A i from det_apply A])
  exact ⟨color P σ,by rwa [det_mask],pair_color P σ,balanced P σ,zero_or_two P σ⟩

end NR53.Blocks
