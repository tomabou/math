import WLMI.Height.Factors
import WLMI.Height.PowerBasis
import Mathlib.Algebra.Algebra.Rat

/-!
# Common rational denominators after decoding a power-basis table

Multiplication by a common denominator has a short integer matrix. Taking a
basis chart of that matrix with all numerator columns appended implements
Cramer's rule for all entries at once. This argument is only an estimate.
No extra simultaneous solve is required by the algorithm.
-/
noncomputable section
namespace WLMI.Height
open Finset Matrix Function WLMI.Flag

variable {K α ι κ : Type} [Field K] [CharZero K] {n b H : ℕ} {θ d : K}
  {c : Fin (n+1) → ℤ}

/-- Evaluation of the rational coordinates used by the array simulation. -/
def evalRat (θ : K) (z : Fin (n+1) → ℚ) : K :=
  ∑ i, (z i : K) * θ^(i:ℕ)

omit [CharZero K] in
theorem evalRat_int (θ : K) (v : Fin (n+1) → ℤ) :
    evalRat θ (fun i => (v i : ℚ)) = value θ v := by
  simp [evalRat,value]

/-- The basis hypothesis is precisely uniqueness of rational coordinates. -/
def UniqueCoords (n : ℕ) (θ : K) : Prop := Injective (evalRat (n:=n) θ)

theorem unique_of_independent
    (hi : LinearIndependent ℚ (fun j : Fin (n+1) => θ^(j:ℕ))) : UniqueCoords n θ := by
  intro v w hvw
  have hs : ∑ i, (v i - w i) • θ^(i:ℕ) = 0 := by
    simp only [Rat.smul_def,Rat.cast_sub,sub_mul,sum_sub_distrib]
    exact sub_eq_zero.mpr hvw
  funext i
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hi (fun j => v j-w j) hs i)

private theorem solve [Fintype κ] [DecidableEq κ] {M : Matrix κ κ ℚ} {V : Matrix κ α ℚ}
    (hm : ∀ i j, Scaled b 1 (M i j)) (hv : ∀ i e, Scaled b 1 (V i e))
    (hd : M.det ≠ 0) :
    Entries (M⁻¹ * V) (Fintype.card κ * (b + Fintype.card κ)) := by
  have h : Entries (side M V) b := by
    refine ⟨1,one_ne_zero,?_,?_⟩
    · rw [abs_one]; exact one_le_pow₀ (by decide)
    · rw [Int.cast_one]
      rintro i (j|e)
      · exact hm i j
      · exact hv i e
  have hb : num (side M V) Sum.inl ≠ 0 := hd
  obtain ⟨z,hz,hb,he⟩ := h.bound.entries hb
  exact ⟨z,hz,hb,fun i e => he i (.inr e)⟩

/-- The columns encode the products of one fixed element with the power basis. -/
def MulBy (θ d : K) (M : Matrix (Fin (n+1)) (Fin (n+1)) ℚ) : Prop :=
  ∀ j, evalRat θ (M.col j) = d * θ^(j:ℕ)

variable {M : Matrix (Fin (n+1)) (Fin (n+1)) ℚ}

theorem MulBy.apply (hm : MulBy θ d M) (v : Fin (n+1) → ℚ) :
    evalRat θ (M *ᵥ v) = d * evalRat θ v := by
  simp only [evalRat,Matrix.mulVec,dotProduct,Rat.cast_sum,Rat.cast_mul,sum_mul]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_left_comm d,← hm j,evalRat,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Matrix.col_apply]
  ring

theorem MulBy.regular (hm : MulBy θ d M) (hi : UniqueCoords n θ) (hd : d ≠ 0) :
    M.det ≠ 0 := by
  rw [← nonsingular_iff_det_ne_zero,← linearIndependent_col_iff,← mulVec_injective_iff]
  intro v w hw
  apply hi
  apply mul_left_cancel₀ hd
  rw [← hm.apply,← hm.apply,hw]

omit [CharZero K] in
/-- Multiplication matrix of an integral denominator over the rationals. -/
theorem Coords.matrix (hc : ∀ i, |c i| ≤ 2^H) (he : θ^(n+1) = value θ c)
    (hd : Coords n θ b d) :
    ∃ M : Matrix (Fin (n+1)) (Fin (n+1)) ℚ,
      MulBy θ d M ∧ ∀ i j, Scaled (b+n*(H+1)) 1 (M i j) := by
  have h (j : Fin (n+1)) : Coords n θ (b+n*(H+1)) (d * θ^(j:ℕ)) :=
    (hd.shifts hc he j.val).mono (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ j.isLt)) _)
  unfold Coords at h
  choose z hz he' using h
  let M : Matrix (Fin (n+1)) (Fin (n+1)) ℚ := Matrix.of fun i j => (z j i : ℚ)
  refine ⟨M,?_,fun i j => ⟨z j i,hz j i,one_mul _⟩⟩
  intro j
  exact (evalRat_int θ (z j)).trans (he' j).symm

/-- The same nonzero integer denominator controls the coordinates of the whole
table. The exponent is polynomial in the degree and the two height parameters. -/
theorem Table.decode (hc : ∀ i, |c i| ≤ 2^H) (he : θ^(n+1) = value θ c)
    (hi : UniqueCoords n θ) {A : Matrix ι α K} (h : Table (powerGauge hc he) A b)
    {T : Matrix (Fin (n+1)) (ι × α) ℚ}
    (ht : ∀ i e, evalRat θ (T.col (i,e)) = A i e) :
    Entries T ((n+1) * (b+n*(H+1)+(n+1))) := by
  obtain ⟨d,hd,hb,hnum⟩ := h
  change Coords n θ b d at hb
  obtain ⟨M,hm,hsmall⟩ := hb.matrix hc he
  have hr := hm.regular hi hd
  have hv (j : Fin (n+1)) (p : ι × α) : Scaled (b+n*(H+1)) 1 ((M*T) j p) := by
    obtain ⟨i,e⟩ := p
    obtain ⟨z,hz,he'⟩ := hnum i e
    have heq : M *ᵥ T.col (i,e) = fun k => (z k : ℚ) := by
      apply hi
      rw [hm.apply,ht,evalRat_int,he']
    exact (Scaled.mono (b:=b) ⟨z j,hz j,(one_mul _).trans (congrFun heq j)⟩
      (Nat.le_add_right _ _))
  have hh := solve hsmall hv hr
  rw [← Matrix.mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hr),Matrix.one_mul,
    Fintype.card_fin] at hh
  exact hh

end WLMI.Height
end
