import NR53.TestPair
import NR15.Tier.Threshold
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Matrix.Block

/-!
Odd responses are only needed up to a nonzero scalar.  We give a
kernel-only interface, so that singular and characteristic-two cases
never require a determinant square root.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier

variable {F M N : Type} [Field F] [AddCommGroup M] [Module F M]
  [AddCommGroup N] [Module F N]

structure Line (F : Type) [Field F] [Module F M] (Z : M → Prop) (x : M) : Prop where
  ne : x ≠ 0
  kill : Z x
  gen : ∀ y, Z y → ∃ t : F, y = t • x

structure Response (F : Type) [Field F] [Module F M] (Z : M → Prop) (x : M) : Prop where
  line : x ≠ 0 → Line F Z x
  nonzero : ∀ y, Line F Z y → x ≠ 0

structure OnKernel (Z : M → Prop) (U : N → Prop)
    (p : M →ₗ[F] N) (q : N →ₗ[F] M) : Prop where
  forward : ∀ x, Z x → U (p x)
  back : ∀ y, U y → Z (q y)
  left : ∀ x, Z x → q (p x) = x
  right : ∀ y, U y → p (q y) = y

variable {Z : M → Prop} {U : N → Prop} {p : M →ₗ[F] N} {q : N →ₗ[F] M} {x : M} {y : N}

theorem OnKernel.symm (e : OnKernel Z U p q) : OnKernel U Z q p :=
  ⟨e.back, e.forward, e.right, e.left⟩

theorem OnKernel.line (e : OnKernel Z U p q) (h : Line F Z x) : Line F U (p x) := by
  refine ⟨fun n => h.ne ?_, e.forward _ h.kill, ?_⟩
  · rw [← e.left _ h.kill, n, map_zero]
  · intro y hy
    obtain ⟨t, ht⟩ := h.gen _ (e.back _ hy)
    exact ⟨t, by rw [← e.right _ hy, ht, map_smul]⟩

theorem OnKernel.transport (e : OnKernel Z U p q) (h : Response F Z x) :
    Response F U (p x) := by
  refine ⟨fun n => e.line (h.line (fun z => n (by rw [z, map_zero]))), ?_⟩
  intro y hy
  exact (e.line (h.line (h.nonzero _ (e.symm.line hy)))).ne

theorem Response.ratio {z : M} (h : Response F Z x) (g : Response F Z z) :
    ∃ t : F, t ≠ 0 ∧ x = t • z := by
  by_cases n : x = 0
  · have e : z = 0 := by
      by_contra a
      exact h.nonzero _ (g.line a) n
    exact ⟨1, one_ne_zero, by rw [e, smul_zero, n]⟩
  obtain ⟨t, ht⟩ := (g.line (g.nonzero _ (h.line n))).gen _ (h.line n).kill
  exact ⟨t, fun a => n (by rw [ht, a, zero_smul]), ht⟩

theorem Response.vanish (h : Response F Z x) (p : M →ₗ[F] N) {z : M}
    (n : z ≠ 0) (hz : Z z) (e : p z = 0) : p x = 0 := by
  by_cases a : x = 0
  · rw [a, map_zero]
  obtain ⟨t, ht⟩ := (h.line a).gen z hz
  have tn : t ≠ 0 := fun k => n (by rw [ht, k, zero_smul])
  rw [ht, map_smul] at e
  exact (smul_eq_zero.mp e).resolve_left tn

open Matrix

section Bipartite
variable {R C : Type} [Fintype R] [Fintype C]

def bipartite (A : Matrix R C F) : Matrix (R ⊕ C) (R ⊕ C) F :=
  fromBlocks 0 A (-Aᵀ) 0

theorem bipartite_iff (A : Matrix R C F) (x : R ⊕ C → F) :
    bipartite A *ᵥ x = 0 ↔ A *ᵥ (x ∘ Sum.inr) = 0 ∧ Aᵀ *ᵥ (x ∘ Sum.inl) = 0 := by
  rw [bipartite, fromBlocks_mulVec, zero_mulVec, zero_add, zero_mulVec, add_zero, neg_mulVec]
  constructor
  · intro e
    exact ⟨funext (fun i => congrFun e (Sum.inl i)), neg_eq_zero.mp
      (funext (fun j => congrFun e (Sum.inr j)))⟩
  · rintro ⟨l, r⟩
    rw [l, r, neg_zero]
    ext i
    cases i <;> rfl

theorem bipartite_alt (A : Matrix R C F) (x : R ⊕ C → F) :
    x ⬝ᵥ bipartite A *ᵥ x = 0 := by
  let u := x ∘ Sum.inl
  let v := x ∘ Sum.inr
  have e : x = Sum.elim u v := by ext i; cases i <;> rfl
  rw [bipartite, fromBlocks_mulVec, zero_mulVec, zero_add, zero_mulVec, add_zero, neg_mulVec]
  change x ⬝ᵥ Sum.elim (A *ᵥ v) (-(Aᵀ *ᵥ u)) = 0
  rw [e, sumElim_dotProduct_sumElim, dotProduct_neg, dotProduct_transpose_mulVec,
    add_neg_cancel]

end Bipartite

section Test
open NR53.Skew
variable {R : Type} [Fintype R] {A : Matrix R R F} {u : R → F}

def nullspace (A : Matrix R R F) (v : R → F) := A *ᵥ v = 0

theorem line_iff : Line F (nullspace A) u ↔ KernelLine A u :=
  ⟨fun h => ⟨h.ne, h.kill, h.gen⟩, fun h => ⟨h.ne, h.kill, h.gen⟩⟩

theorem response_of_test (a : Alt A)
    (h : ∀ z, Regular (border A z) ↔ z ⬝ᵥ u ≠ 0) :
    Response F (nullspace A) u := by
  classical
  constructor
  · intro n
    obtain ⟨i, ni⟩ := Function.ne_iff.mp n
    let z : R → F := Pi.single i 1
    have hit : z ⬝ᵥ u ≠ 0 := by simpa [z] using ni
    obtain ⟨x, hx, ex⟩ := ((h z).mpr hit).line a
    have eq : u = (z ⬝ᵥ u) • x := by
      apply NR53.Skew.dual_eq
      intro c
      have e : (c - (c ⬝ᵥ x) • z) ⬝ᵥ x = 0 := by
        rw [sub_dotProduct, smul_dotProduct, ex, smul_eq_mul, mul_one, sub_self]
      have h0 : (c - (c ⬝ᵥ x) • z) ⬝ᵥ u = 0 := by
        by_contra b
        exact (hx.test a).mp ((h _).mpr b) e
      rw [sub_dotProduct, smul_dotProduct, smul_eq_mul] at h0
      rw [dotProduct_smul, smul_eq_mul, mul_comm]
      exact sub_eq_zero.mp h0
    refine ⟨n, ?_, ?_⟩
    · rw [nullspace, eq, mulVec_smul, hx.kill, smul_zero]
    · intro y hy
      obtain ⟨t, ht⟩ := hx.gen _ hy
      exact ⟨t / (z ⬝ᵥ u), by
        conv => rhs; arg 2; rw [eq]
        rw [smul_smul, div_mul_cancel₀ _ hit, ← ht]⟩
  · intro y hy e
    obtain ⟨i, ni⟩ := Function.ne_iff.mp hy.ne
    let z : R → F := Pi.single i 1
    have hit : z ⬝ᵥ y ≠ 0 := by simpa [z] using ni
    exact (h z).mp (((line_iff.mp hy).test a).mpr hit) (by rw [e, dotProduct_zero])

theorem Response.test (h : Response F (nullspace A) u) (a : Alt A) (z : R → F) :
    Regular (border A z) ↔ z ⬝ᵥ u ≠ 0 := by
  by_cases n : u = 0
  · rw [n, dotProduct_zero]
    constructor
    · intro r
      obtain ⟨x, k, _⟩ := r.line a
      exact False.elim (h.nonzero x (line_iff.mpr k) n)
    · exact fun e => False.elim (e rfl)
  · exact (line_iff.mp (h.line n)).test a

end Test
end NR15.Tier
