import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The two-dimensional algebra in the local interaction lemma

This file treats the identities in the common-neighbor case of Lemma 4 in
paper.tex. The input consists of normalized two-dimensional blocks and the
one-coordinate determinant identities. The theorem commonNeighbors proves
the identity after simultaneous elimination of finitely many independent
vertices. The regularity of a linear solve is expressed by uniqueness.
The field can be a rational function field of any characteristic.
-/

set_option autoImplicit false

namespace SymbolicRank

variable {F : Type*} [Field F]

abbrev V (F : Type*) := F × F
abbrev Block (F : Type*) [Field F] := V F →ₗ[F] V F

def e (F : Type*) [Field F] : V F := (1, 0)

def bracket (v w : V F) : F := v.1 * w.2 - v.2 * w.1

/-- Two coefficients determine the middle column. The two tests use 1
and any q different from 0 and 1. For small fields pass to an extension. -/
theorem axis (c w : V F) (p d q : F)
    (hc : c.2 ≠ 0) (hq : q ≠ 0) (hq1 : q ≠ 1)
    (h : ∀ t : F, bracket (e F + t • c)
      (p • e F + t • w + (t^2 * d) • c) = 0) :
    w = p • c + d • e F := by
  let A := w.2 - p * c.2
  let B := d * c.2 + c.1 * w.2 - c.2 * w.1
  have hp (t : F) : t * A + t^2 * B = 0 := by
    rw [← h t]
    simp [A, B, bracket, e, smul_eq_mul]
    ring
  have h1 : A + B = 0 := by simpa using hp 1
  have h2 : A + q * B = 0 := by
    apply mul_left_cancel₀ hq
    linear_combination hp q
  have hB : B = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hq1)
    linear_combination h2 - h1
  have hA : A = 0 := by simpa [hB] using h1
  dsimp [A] at hA
  dsimp [B] at hB
  apply Prod.ext
  · apply mul_left_cancel₀ hc
    change c.2 * w.1 = c.2 * (p * c.1 + d * (1:F))
    linear_combination c.1 * hA - hB
  · simpa [e, smul_eq_mul] using sub_eq_zero.mp hA

/-- An axis identity in block notation. This is used twice, with
different choices of L, B, A and z. -/
theorem align (L B A : Block F) (z : V F) (p d q : F)
    (hB : (B (e F)).2 ≠ 0) (hq : q ≠ 0) (hq1 : q ≠ 1)
    (hL : L (e F) = p • e F) (hA : A z = d • e F)
    (h : ∀ t : F, bracket (e F + t • B (e F))
       (L (e F + t • z) + t • B (A (e F + t • z))) = 0) :
    L z + B (A (e F)) = p • B (e F) + d • e F := by
  apply axis _ _ _ _ q hB hq hq1
  intro t
  rw [← h t]
  congr 1
  simp only [map_add, map_smul, hA, hL]
  module

/-- The two columns of the adjugate relation, without any determinant
inversion assumption. -/
theorem partner (a b c d : F) :
    (a*d + b*(-c), c*d + d*(-c)) = (a*d-b*c) • e F ∧
    (d*a + (-b)*c, (-c)*a + a*c) = (a*d-b*c) • e F := by
  constructor <;> apply Prod.ext <;> simp [e, smul_eq_mul] <;> ring

/-- Cubic and quartic equations for an active pair. -/
theorem pairReversal (p q u t r s w : F) (hu : u ≠ 0)
    (h1 : u * (r - t) = 0) (h2 : u * (w - p) = 0)
    (h3 : u^2 * (q+s) = 0) :
    r = t ∧ w = p ∧ s = -q := by
  have hr := (mul_eq_zero.mp h1).resolve_left hu
  have hw := (mul_eq_zero.mp h2).resolve_left hu
  have hs := (mul_eq_zero.mp h3).resolve_left (pow_ne_zero 2 hu)
  exact ⟨sub_eq_zero.mp hr, sub_eq_zero.mp hw, eq_neg_of_add_eq_zero_left
    (by rwa [add_comm])⟩

variable {I : Type*} [Fintype I]

/-- Fixed point after eliminating D. Here A_k = C_kj, R_k = adj A_k,
T_k = C_ik, C_kl are the internal blocks, L = C_ij. -/
def response (C : I → I → Block F) (A R : I → Block F)
    (x s : I → F) (w : I → V F) : Prop :=
  ∀ k, w k = x k • (A k (e F + ∑ l, s l • R l (e F)) +
    ∑ l, C k l (w l))

/-- The simultaneous conclusion from the first family of axis equations. -/
theorem solveInternal
    (C : I → I → Block F) (A R : I → Block F)
    (P : I → I → F) (x s d : I → F)
    (hP : ∀ k l, C k l (e F) = P k l • e F)
    (hs : ∀ k, s k = x k * (1 + ∑ l, P k l * s l))
    (hid : ∀ k l, C k l (A l (e F)) + A k (R l (e F)) =
                    P k l • A k (e F) + d l • e F) :
    response C A R x s (fun k =>
      s k • (A k (e F) + (∑ l, d l * s l) • e F)) := by
  intro k
  let D := ∑ l, d l * s l
  let v := A k (e F)
  have hsum :
      (∑ l, s l • A k (R l (e F))) +
      (∑ l, s l • (C k l (A l (e F)) + D • (P k l • e F))) =
      (∑ l, P k l * s l) • v + D • e F +
      (∑ l, P k l * s l) • (D • e F) := by
    conv_rhs =>
      lhs
      rhs
      unfold D
    rw [Finset.sum_smul, Finset.sum_smul, Finset.sum_smul,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    have hkl := hid k l
    have hsub := eq_sub_of_add_eq hkl
    rw [hsub]
    dsimp [v]
    rw [← Finset.sum_smul]
    module
  change s k • (v + D • e F) =
    x k • (A k (e F + ∑ l, s l • R l (e F)) +
      ∑ l, C k l (s l • (A l (e F) + D • e F)))
  simp only [map_add, map_sum, map_smul, hP]
  rw [add_assoc, hsum]
  conv_lhs => lhs; rw [hs k]
  dsimp [v]
  module

/-- The axis equations at the endpoints imply the claimed global
proportionality once the simultaneous response has been evaluated. -/
theorem combineEndpoint (L : Block F) (A R T : I → Block F)
    (s d : I → F) (p : F)
    (hL : L (e F) = p • e F)
    (hV : ∀ k, L (R k (e F)) + T k (A k (e F)) =
                    p • T k (e F) + d k • e F) :
    L (e F + ∑ k, s k • R k (e F)) +
      (∑ k, T k (s k • (A k (e F) + (∑ l, d l * s l) • e F))) =
    (p + ∑ l, d l * s l) • (e F + ∑ k, s k • T k (e F)) := by
  let D := ∑ l, d l * s l
  have hsum :
      (∑ k, s k • L (R k (e F))) +
      (∑ k, s k • (T k (A k (e F)) + D • T k (e F))) =
      (p + D) • (∑ k, s k • T k (e F)) + D • e F := by
    conv_rhs => rhs; unfold D
    rw [Finset.sum_smul, Finset.smul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [eq_sub_of_add_eq (hV k)]
    module
  simp only [map_add, map_sum, map_smul, hL]
  rw [add_assoc, hsum]
  dsimp [D]
  module

/-- Main local calculation. Each of the axis assumptions uses a change at
just one vertex. No hypothesis here is the desired simultaneous identity. -/
theorem commonNeighbors
    (C : I → I → Block F) (A R T : I → Block F) (L : Block F)
    (P : I → I → F) (x s d : I → F) (p q : F)
    (hq : q ≠ 0) (hq1 : q ≠ 1)
    (hA : ∀ k, (A k (e F)).2 ≠ 0)
    (hT : ∀ k, (T k (e F)).2 ≠ 0)
    (hL : L (e F) = p • e F)
    (hP : ∀ k l, C k l (e F) = P k l • e F)
    (hC : ∀ k, C k k = 0)
    (hdiag : ∀ k, P k k = 0)
    (hAR : ∀ k, A k (R k (e F)) = d k • e F)
    (hRA : ∀ k, R k (A k (e F)) = d k • e F)
    (hpair : ∀ k l, k ≠ l → ∀ t : F, bracket (e F + t • A k (e F))
       (C k l (e F + t • A l (e F)) +
            t • A k (R l (e F + t • A l (e F)))) = 0)
    (hend : ∀ k, ∀ t : F, bracket (e F + t • T k (e F))
       (L (e F + t • R k (e F)) +
            t • T k (A k (e F + t • R k (e F)))) = 0)
    (hs : ∀ k, s k = x k * (1 + ∑ l, P k l * s l))
    (w : I → V F)
    (regular : ∀ u, response C A R x s u → w = u) :
    L (e F + ∑ k, s k • R k (e F)) + (∑ k, T k (w k)) =
       (p + ∑ k, d k * s k) • (e F + ∑ k, s k • T k (e F)) := by
  have hkeys : ∀ k l, C k l (A l (e F)) + A k (R l (e F)) =
                  P k l • A k (e F) + d l • e F := by
    intro k l
    by_cases h : k = l
    · subst l
      simp [hC, hdiag, hAR]
    · exact align (C k l) (A k) (R l) (A l (e F)) (P k l) (d l) q
        (hA k) hq hq1 (hP k l) (hRA l) (hpair k l h)
  rw [regular _ (solveInternal C A R P x s d hP hs hkeys)]
  apply combineEndpoint L A R T s d p hL
  intro k
  exact align L (T k) (A k) (R k (e F)) p (d k) q
    (hT k) hq hq1 hL (hAR k) (hend k)

/-- An output row annihilating the shifted input also kills the
simultaneously shifted column obtained in commonNeighbors. -/
theorem annihilate (a : V F →ₗ[F] F) (b u : V F) (t : F)
    (ha : a b = 0) (hu : u = t • b) : a u = 0 := by
  rw [hu, map_smul, ha, smul_zero]

end SymbolicRank

#print axioms SymbolicRank.commonNeighbors
