import GMP.Graphic.Probes
import UMP.FrozenDet

/-!
# Inverse support from cut prices

Each cofactor term supplies all but one edge of a matching. The missing
edge need not be a contact. A level sum exceeding the root date would
give it strictly positive slack, contradicting tightness of the selection.
This argument only uses prices on real, nonzero entries of the table.
-/

namespace GMP.Graphic

open Matrix Finset UMP.Frozen

variable {I V : Type} [DecidableEq I] [Fintype I]

/-- Every permutation supported except possibly at column j has its
missing edge below the deadline. -/
def CofactorBound (A : Mat I I) (r c : I → ℤ) (D : ℤ) : Prop :=
  ∀ (σ : Equiv.Perm I) (j : I), (∀ i, i ≠ j → A (σ i) i ≠ 0) → r (σ j) + c j ≤ D

theorem cofactor_of_chart [DecidableEq V] [Fintype V]
    {L : Selection V I} {S : Support V} {d : Chart V} {A : V → V → Bit} {k : ℕ}
    (adm : d.Admissible S) (feas : d.Feasible A)
    (vertices : L.vertices = S.vertices) (singles : S.singles.card = 2*k)
    (tight : (S.real.card : ℤ) = k*d.d) :
    CofactorBound (L.minor A) (d.level ∘ L.row) (d.level ∘ L.col) d.d := by
  intro σ j hrest
  have cover : Matches S.vertices (L.edges σ) := vertices ▸ L.matches_vertices σ
  by_contra! hh
  have hl : 0 < d.slack (L.edge σ j) := by
    have h : 0 ≤ ∑ H ∈ d.cuts, d.weight H * inside H (L.edge σ j) := by
      apply Finset.sum_nonneg
      intro H hH
      exact mul_nonneg (adm.positive H hH).le (by unfold inside; split <;> norm_num)
    change d.d < d.level (L.row (σ j)) + d.level (L.col j) at hh
    simp only [Selection.edge, Chart.slack, Chart.deadline] at h ⊢
    omega
  have all : ∀ e ∈ L.edges σ, 0 ≤ d.slack e := by
    intro e he
    obtain ⟨i, _, rfl⟩ := mem_image.mp he
    by_cases h : i = j
    · exact h ▸ hl.le
    · exact feas _ _ (hrest i h)
  have ht := (adm.bound_and_equality cover singles all).2.mp tight
  have hz := ht.1 (L.edge σ j) (mem_image.mpr ⟨j, mem_univ _, rfl⟩)
  exact hl.ne' hz

variable {A : Mat I I} {r c : I → ℤ} {D : ℤ}

/-- In fact the same zero holds on every cofactor of a singular selection. -/
theorem CofactorBound.cramer_zero (h : CofactorBound A r c D)
    (i j : I) (large : D < r i + c j) :
    cramer A (Pi.single i 1) j = 0 := by
  rw [cramer_apply, det_apply']
  apply Finset.sum_eq_zero
  intro σ _
  apply mul_eq_zero_of_right
  by_contra nonzero
  have hn (q : I) : (A.updateCol j (Pi.single i 1)) (σ q) q ≠ 0 := by
    intro hz
    exact nonzero (Finset.prod_eq_zero (mem_univ q) hz)
  have hj := hn j
  rw [updateCol_self, Pi.single_apply] at hj
  have he : σ j = i := by split at hj <;> simp_all only [ne_eq, not_true_eq_false]
  have hb := h σ j fun q hq => by simpa only [updateCol_ne hq] using hn q
  rw [he] at hb
  exact large.not_ge hb

theorem CofactorBound.inverse_zero (h : CofactorBound A r c D) (ha : A.det ≠ 0)
    (i j : I) (large : D < r i + c j) : A⁻¹ j i = 0 := by
  have hz := h.cramer_zero i j large
  rw [← det_smul_inv_mulVec_eq_cramer A _ (isUnit_iff_ne_zero.mpr ha),
      bit_one ha, one_smul, mulVec_single_one] at hz
  exact hz

theorem CofactorBound.solve (h : CofactorBound A r c D) (ha : A.det ≠ 0)
    (z : Vec I) (f : ℤ) (rhs : ∀ i, z i ≠ 0 → f ≤ r i) (j : I)
    (high : D - f < c j) : (A⁻¹ *ᵥ z) j = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  by_cases az : z i = 0
  · exact mul_eq_zero_of_right _ az
  · have := rhs i az
    exact mul_eq_zero_of_left (h.inverse_zero ha i j (by omega)) _

/-- The inverse inequality in a symmetric contact table. -/
def Ceiling (N : Mat I I) (lev : I → ℤ) (D : ℤ) : Prop :=
  ∀ i j, D < lev i + lev j → N⁻¹ i j = 0

/-- Symmetric form of a rectangular contact block. -/
def alternating (A : Mat I I) : Mat (I ⊕ I) (I ⊕ I) := fromBlocks 0 A Aᵀ 0

theorem inv_alternating (ha : A.det ≠ 0) :
    (alternating A)⁻¹ = alternating (A⁻¹)ᵀ := by
  apply Matrix.inv_eq_right_inv
  have h := isUnit_iff_ne_zero.mpr ha
  have ht : Aᵀ * (A⁻¹)ᵀ = 1 := by rw [← transpose_mul, A.nonsing_inv_mul h, transpose_one]
  simp only [alternating, fromBlocks_multiply, transpose_transpose, Matrix.zero_mul,
    Matrix.mul_zero, zero_add, add_zero, ht, A.mul_nonsing_inv h, fromBlocks_one]

theorem det_alternating (ha : A.det ≠ 0) : (alternating A).det ≠ 0 := by
  have h := isUnit_iff_ne_zero.mpr ha
  have ht : Aᵀ * (A⁻¹)ᵀ = 1 := by rw [← transpose_mul, A.nonsing_inv_mul h, transpose_one]
  have eq : alternating A * alternating (A⁻¹)ᵀ = 1 := by
    simp only [alternating, fromBlocks_multiply, transpose_transpose, Matrix.zero_mul,
      Matrix.mul_zero, zero_add, add_zero, ht, A.mul_nonsing_inv h, fromBlocks_one]
  exact left_ne_zero_of_mul (by rw [← Matrix.det_mul, eq, Matrix.det_one]; exact one_ne_zero :
    (alternating A).det * (alternating (A⁻¹)ᵀ).det ≠ 0)

/-- Lift from the two complementary sides of a minor to the full alternating table. -/
theorem CofactorBound.ceiling (h : CofactorBound A r c D) (ha : A.det ≠ 0) :
    Ceiling (alternating A) (Sum.elim r c) D := by
  intro i j hi
  rw [inv_alternating ha]
  rcases i with i|i <;> rcases j with j|j
  · rfl
  · exact h.inverse_zero ha i j hi
  · exact h.inverse_zero ha j i (by rw [add_comm]; exact hi)
  · rfl

theorem Ceiling.kill {N : Mat I I} {lev : I → ℤ} (h : Ceiling N lev D)
    (z : Vec I) (f : ℤ) (rhs : ∀ j, z j ≠ 0 → f ≤ lev j) (i : I)
    (high : D - f < lev i) : (N⁻¹ *ᵥ z) i = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  by_cases hz : z j = 0
  · exact mul_eq_zero_of_right _ hz
  · have := rhs j hz
    exact mul_eq_zero_of_left (h i j (by omega)) _

end GMP.Graphic
