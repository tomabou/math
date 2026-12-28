import GMP.Graphic.Prices

/-!
# Solutions of the local alternating equation

The bordered local block sees just one nonzero terminal coordinate.
The entry on that coordinate normalizes any solution of M v = ρ. The
bound for the normalized solution follows from the inverse support
inequality. A coordinate in the original graph can serve as a replacement
reader when it sees the kernel and kills every vector below the cutoff.
-/

namespace GMP.Graphic

open Matrix

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {M : Mat I I} {lev : I → ℤ} {D f : ℤ}

theorem Ceiling.reindex (h : Ceiling M lev D) (e : J ≃ I) :
    Ceiling (M.submatrix e e) (lev ∘ e) D := by
  intro i j hij
  rw [inv_submatrix_equiv]
  exact h (e i) (e j) hij

/-- Upper support condition on the nonzeros of a vector. -/
def Below (lev : I → ℤ) (j : ℤ) (v : Vec I) : Prop :=
  ∀ x, j < lev x → v x = 0

/-- Lower support condition on a right side. -/
def Above (lev : I → ℤ) (f : ℤ) (v : Vec I) : Prop :=
  ∀ x, v x ≠ 0 → f ≤ lev x

def pin (M : Mat I I) (a : I) : Mat (I ⊕ Unit) (I ⊕ Unit) :=
  border M (Pi.single a 1) (Pi.single a 1) 0

def grades (lev : I → ℤ) (D : ℤ) (a : I) :=
  Sum.elim lev (fun _ : Unit => D - lev a)

/-- Data used to expose a level-t coordinate of an odd local block. -/
structure Pinned (M : Mat I I) (lev : I → ℤ) (D : ℤ) (a : I) (w : Vec I) : Prop where
  unit : w a = 1
  null : M *ᵥ w = 0
  regular : (pin M a).det ≠ 0
  height : Ceiling (pin M a) (grades lev D a) D

theorem pin_mul (M : Mat I I) (a : I) (v : Vec I) :
    pin M a *ᵥ Sum.elim v 0 = Sum.elim (M *ᵥ v) (fun _ => v a) := by
  rw [pin, border, fromBlocks_mulVec]
  have e : (Sum.elim v (0 : Unit → Bit) ∘ Sum.inr) = (0 : Unit → Bit) := rfl
  have g : (Sum.elim v (0 : Unit → Bit) ∘ Sum.inl) = v := rfl
  rw [e, g, mulVec_zero, add_zero, mulVec_zero, add_zero]
  congr 1
  funext u
  change Pi.single a (1 : Bit) ⬝ᵥ v = v a
  rw [single_dotProduct, one_mul]

namespace Pinned

variable {a : I} {w v : Vec I}

theorem solve_eq (p : Pinned M lev D a w) (v : Vec I) :
    (pin M a)⁻¹ *ᵥ Sum.elim (M *ᵥ v) (fun _ => v a) = Sum.elim v 0 := by
  rw [← pin_mul M a v, mulVec_mulVec,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr p.regular), one_mulVec]

theorem kernel_level (p : Pinned M lev D a w) : Below lev (lev a) w := by
  have eq := p.solve_eq w
  rw [p.null, p.unit] at eq
  intro x hx
  have rhs : Above (grades lev D a) (D - lev a)
      (Sum.elim (0 : Vec I) (fun _ : Unit => (1 : Bit))) := by
    rintro (j|j) h
    · exact False.elim (h rfl)
    · exact le_rfl
  have h := p.height.kill _ _ rhs (.inl x) (by simp [grades]; omega)
  rw [eq] at h
  exact h

theorem unique (p : Pinned M lev D a w) (hv : M *ᵥ v = 0) (hz : v a = 0) :
    v = 0 := by
  have eq := p.solve_eq v
  rw [hv, hz] at eq
  have e : Sum.elim (0 : Vec I) (fun _ : Unit => (0 : Bit)) = (0 : Vec (I ⊕ Unit)) := by
    funext x
    cases x <;> rfl
  rw [e, mulVec_zero] at eq
  exact funext fun i => (congrFun eq (.inl i)).symm

theorem normalized (p : Pinned M lev D a w) (hv : Above lev f (M *ᵥ v))
    (hz : v a = 0) : Below lev (D - f) v := by
  intro x hx
  have eq := p.solve_eq v
  rw [hz] at eq
  have rhs : Above (grades lev D a) f
      (Sum.elim (M *ᵥ v) (fun _ : Unit => (0 : Bit))) := by
    rintro (i|i) h
    · exact hv i h
    · exact False.elim (h rfl)
  have h := p.height.kill _ _ rhs (.inl x) hx
  rw [eq] at h
  exact h

theorem normalized_sub (p : Pinned M lev D a w) (hv : Above lev f (M *ᵥ v)) :
    Below lev (D - f) (v - v a • w) := by
  apply p.normalized
  · rwa [mulVec_sub, mulVec_smul, p.null, smul_zero, sub_zero]
  · simp [p.unit]

/-- The coefficient is unique as soon as the cutoff is below the exposed slot. -/
theorem kernel_eq (p : Pinned M lev D a w) (hz : M *ᵥ v = 0) :
    v = v a • w := by
  apply sub_eq_zero.mp
  apply p.unique
  · rw [mulVec_sub, mulVec_smul, p.null, hz, smul_zero, sub_zero]
  · simp [p.unit]

theorem high_only (p : Pinned M lev D a w) (hv : Above lev f (M *ᵥ v))
    (x : I) (hx : D - f < lev x) : v x = v a * w x :=
  sub_eq_zero.mp (p.normalized_sub hv x hx)

theorem all_low (p : Pinned M lev D a w) (hv : Above lev f (M *ᵥ v))
    (h : lev a ≤ D - f) : Below lev (D - f) v := by
  intro i hi
  rw [p.high_only hv i hi, p.kernel_level i (by omega), mul_zero]

theorem decompose (p : Pinned M lev D a w) (hv : Above lev f (M *ᵥ v)) :
    ∃ α : Bit, Below lev (D - f) (v - α • w) ∧ (lev a ≤ D-f → α = 0) := by
  by_cases h : lev a ≤ D-f
  · exact ⟨0, by simpa only [zero_smul, sub_zero] using p.all_low hv h, fun _ => rfl⟩
  · exact ⟨v a, p.normalized_sub hv, fun hf => (h hf).elim⟩

/-- Read the normalizing coefficient using a linear form on original coordinates. -/
theorem read (p : Pinned M lev D a w) (hv : Above lev f (M *ᵥ v))
    (r : Vec I →ₗ[Bit] Bit) (rw : r w = 1)
    (hr : ∀ u, Below lev (D-f) u → Above lev f (M *ᵥ u) → r u = 0) :
    r v = v a := by
  have hz := hr _ (p.normalized_sub hv)
    (by rwa [mulVec_sub, mulVec_smul, p.null, smul_zero, sub_zero])
  simpa only [map_sub, map_smul, rw, smul_eq_mul, mul_one, sub_eq_zero] using hz

/-- Normalization by that original-coordinate reader works above and below
the first node where the exposure crosses the cutoff. -/
theorem normalize_read (p : Pinned M lev D a w) (hv : Above lev f (M *ᵥ v))
    (r : Vec I →ₗ[Bit] Bit)
    (hr : D-f < lev a → r w = 1 ∧
      ∀ u, Below lev (D-f) u → Above lev f (M *ᵥ u) → r u = 0) :
    Below lev (D-f) (v - r v • w) := by
  by_cases small : D - f < lev a
  · rw [p.read hv r (hr small).1 (hr small).2]
    exact p.normalized_sub hv
  · apply p.all_low _ (by omega)
    rwa [mulVec_sub, mulVec_smul, p.null, smul_zero, sub_zero]

theorem of_alternating {A : Mat J J} {r c : J → ℤ} (ht : CofactorBound A r c D)
    (ha : A.det ≠ 0) (e : I ⊕ Unit ≃ J ⊕ J)
    (eq : pin M a = (alternating A).submatrix e e)
    (g : grades lev D a = Sum.elim r c ∘ e)
    (hw : w a = 1) (hk : M *ᵥ w = 0) : Pinned M lev D a w := by
  refine ⟨hw, hk, ?_, ?_⟩
  · rw [eq, det_submatrix_equiv_self]
    exact det_alternating ha
  · rw [eq, g]
    exact (ht.ceiling ha).reindex e

end Pinned
end GMP.Graphic
