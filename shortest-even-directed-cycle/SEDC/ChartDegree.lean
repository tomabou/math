import SEDC.Restriction
import WeightedEdmonds.Local.Parametrization
import WeightedEdmonds.Valuation.Residue

/-!
# Parameter degree of the common model

Only the common small matrix and the final weights carry parameters.
The two factors from the outer basis have parameter degree zero, and each
inner basis element has degree at most the size of the small matrix.
A parameter for the linear combination and a global scalar account for
the other two degrees.
-/

noncomputable section
set_option autoImplicit false

namespace SEDC.Chart

open MvPolynomial
open WSlope.Param (Nested Bounded bound_det boundC boundX)

/-- Maximum total degree in the parameters, independently of the order
of the original matrices. -/
def response (t : ℕ) := 2 + 2*t

variable {t : ℕ}

section Bounds

variable {k : Type} [Field k]

private theorem bounded_one {α σ : Type} (d : ℕ) :
    Bounded (1 : Nested α σ k) d := by
  classical
  intro m
  rw [coeff_one]
  split <;> simp

private theorem bounded_outer (i : Outer t) :
    Bounded (outer t (MvPolynomial (Param t) k) i) 0 := by
  cases i with
  | none => exact bounded_one _
  | some i => exact boundX i

private theorem bounded_core (i j : Fin t) :
    Bounded (core (small (X : Param t → MvPolynomial (Param t) k)) i j) 1 := by
  rw [core_entry]
  apply WSlope.Param.Bounded.add
  · split
    · exact bounded_one _
    · intro m
      simp
  · rw [small, Matrix.of_apply]
    exact (boundC (totalDegree_X _).le).mul (boundX _)

private theorem bounded_inner (i : Inner t) :
    Bounded (inner (small (X : Param t → MvPolynomial (Param t) k)) i) t := by
  match i with
  | none =>
    rw [inner]
    simpa only [Fintype.card_fin] using bound_det _ (bounded_core (t := t) (k := k))
  | some (a,b) =>
    rw [inner, Matrix.adjugate_apply]
    let M := core (small (X : Param t → MvPolynomial (Param t) k))
    have h : ∀ i j, Bounded ((M.updateRow b (Pi.single a 1)) i j) 1 := by
      intro i j
      rw [Matrix.updateRow_apply]
      split
      · rw [Pi.single_apply]
        split
        · exact bounded_one _
        · intro m
          simp
      · exact bounded_core i j
    simpa only [Fintype.card_fin, Nat.zero_add] using (boundX a).mul (bound_det _ h)

/-- Degree bound for every coefficient of the local polynomial. -/
theorem model_degree (t : ℕ) (k : Type) [Field k] (i : Fin t →₀ ℕ) :
    (model t k i).totalDegree ≤ response t := by
  let Z : Param t → MvPolynomial (Param t) k := X
  have hc (z : Param t) : Bounded (C (Z z) : Nested (Param t) (Fin t) k) 1 :=
    boundC (totalDegree_X z).le
  have hs : Bounded (lin C (tensor (outer t _) (inner (small Z)))
      (fun q => Z (some (.inr q)))) (1 + (0 + 0 + (t + t))) := by
    intro m
    rw [lin, coeff_sum]
    apply totalDegree_finsetSum_le
    intro q _
    have ho := (bounded_outer (k := k) q.1).mul (bounded_outer q.2.1)
    have hi := (bounded_inner (k := k) q.2.2.1).mul (bounded_inner q.2.2.2)
    exact (hc (some (.inr q))).mul (ho.mul hi) m
  exact ((hc none).mul hs i).trans (by unfold response; omega)

/-- Substituting parameters of degree at most `d` multiplies the bound by `d`. -/
theorem decode_degree {α : Type} {d : ℕ} (z : Param t → MvPolynomial α k)
    (hz : ∀ j, (z j).totalDegree ≤ d) (i : Fin t →₀ ℕ) :
    (coeff i (decode z)).totalDegree ≤ d * response t := by
  rw [← model_at C z i]
  exact Weighted.Count.degree_subst z hz _ (model_degree t k i)

/-- Restriction of the common model to the degree-four local box. -/
def boxModel (t : ℕ) (k : Type) [CommRing k] (i : WSlope.Global.Local t 4) :=
  model t k (WSlope.box (Fin t) 4 i)

theorem boxModel_degree (i : WSlope.Global.Local t 4) :
    (boxModel t k i).totalDegree ≤ response t :=
  model_degree t k _

theorem boxModel_at {L : Type} [CommRing L] (φ : k →+* L) (z : Param t → L)
    (i : WSlope.Global.Local t 4) :
    eval₂Hom φ z (boxModel t k i) = coeff (WSlope.box (Fin t) 4 i) (decode z) :=
  model_at φ z _

section Frame

open WSlope.Global (Block)

variable {m n r : ℕ} {α : Type}

private theorem matrix_degree {a b : ℕ}
    (A : Rect m n (MvPolynomial α k)) (B : Rect n r (MvPolynomial α k))
    (hA : ∀ i j, (A i j).totalDegree ≤ a) (hB : ∀ i j, (B i j).totalDegree ≤ b)
    (i : Fin m) (j : Fin r) :
    ((A * B) i j).totalDegree ≤ a + b := by
  rw [Matrix.mul_apply]
  exact totalDegree_finsetSum_le fun u _ =>
    (totalDegree_mul _ _).trans (Nat.add_le_add (hA i u) (hB u j))

private theorem collect_degree
    (x : Fin n → Fin n → Outer t → MvPolynomial α k)
    (v : Fin n → Fin n → Inner t → MvPolynomial α k)
    (hx : ∀ i j p, (x i j p).totalDegree ≤ 1)
    (hv : ∀ i j q, (v i j q).totalDegree ≤ 2) (q : Four t) :
    (collect x v q).totalDegree ≤ 6 := by
  simp only [collect, Finset.sum_apply]
  apply totalDegree_finsetSum_le
  intro i _
  apply totalDegree_finsetSum_le
  intro j _
  apply totalDegree_finsetSum_le
  intro a _
  apply totalDegree_finsetSum_le
  intro b _
  split
  · rw [weights]
    have ho : (x i a q.1 * x j b q.2.1).totalDegree ≤ 2 :=
      (totalDegree_mul _ _).trans (Nat.add_le_add (hx i a q.1) (hx j b q.2.1))
    have hu : (v a i q.2.2.1 * v b j q.2.2.2).totalDegree ≤ 4 :=
      (totalDegree_mul _ _).trans (Nat.add_le_add (hv a i q.2.2.1) (hv b j q.2.2.2))
    have hw : (v a j q.2.2.1 * v b i q.2.2.2).totalDegree ≤ 4 :=
      (totalDegree_mul _ _).trans (Nat.add_le_add (hv a j q.2.2.1) (hv b i q.2.2.2))
    exact (totalDegree_mul _ _).trans
      (Nat.add_le_add ho ((totalDegree_add _ _).trans (max_le hu hw)))
  · simp

/-- The parameter map on the normalized frame has degree at most six,
including the products obtained by collecting the marked pairs. -/
theorem params_degree (e : Block t (Labels n)) (B R : Rect n n (MvPolynomial α k))
    (hB : ∀ i j, (B i j).totalDegree ≤ 1) (hR : ∀ i j, (R i j).totalDegree ≤ 1)
    (z : Param t) : (params e 1 1 B R z).totalDegree ≤ 6 := by
  have hl (i j) : (left e (1 : Labels n → MvPolynomial α k) i j).totalDegree ≤ 0 := by
    rw [left, Matrix.of_apply]
    split <;> simp
  have hr (i j) : (right e (MvPolynomial α k) i j).totalDegree ≤ 0 := by
    rw [right, Matrix.of_apply]
    split <;> simp
  have hw := matrix_degree R (left e 1) hR hl
  have hv := matrix_degree (right e _) R hr hR
  have hx (i j p) : (linearPart e 1 B i j p).totalDegree ≤ 1 := by
    cases p with
    | none => exact hB i j
    | some a =>
      rw [linearPart]
      split <;> simp
  have hc (i j q) : (coeffs R (R * left e 1) (right e _) i j q).totalDegree ≤ 2 := by
    match q with
    | none => exact (hR i j).trans (by decide)
    | some (a,b) =>
      rw [coeffs, totalDegree_neg]
      exact (totalDegree_mul _ _).trans (Nat.add_le_add (hw i a) (hv b j))
  match z with
  | none => simp [params, pack]
  | some (.inl (i,j)) => exact (matrix_degree _ _ hr hw i j).trans (by decide)
  | some (.inr q) => exact collect_degree _ _ hx hc q

end Frame

end Bounds

section Naturality

open WSlope.Global (Block)

variable {n : ℕ} {k L : Type} [CommRing k] [CommRing L]

private theorem map_collect (φ : k →+* L)
    (x : Fin n → Fin n → Outer t → k) (v : Fin n → Fin n → Inner t → k)
    (x' : Fin n → Fin n → Outer t → L) (v' : Fin n → Fin n → Inner t → L)
    (hx : ∀ i j p, φ (x i j p) = x' i j p)
    (hv : ∀ i j q, φ (v i j q) = v' i j q) (q : Four t) :
    φ (collect x v q) = collect x' v' q := by
  simp only [collect, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  split <;> simp [weights, hx, hv]

/-- The parameters of a frame specialize to the parameters of the
specialized frame. -/
theorem map_params (φ : k →+* L) (e : Block t (Labels n)) (B R : Rect n n k) :
    φ ∘ params e 1 1 B R = params e 1 1 (B.map φ) (R.map φ) := by
  have hl : (left e (1 : Labels n → k)).map φ = left e 1 := by
    refine Matrix.ext fun i j => ?_
    simp [left, apply_ite φ]
  have hr : (right e k).map φ = right e L := by
    refine Matrix.ext fun i j => ?_
    simp [right, apply_ite φ]
  have hw : (R * left e 1).map φ = R.map φ * left e 1 := by rw [Matrix.map_mul, hl]
  have hv : (right e k * R).map φ = right e L * R.map φ := by rw [Matrix.map_mul, hr]
  have hx (i j p) : φ (linearPart e 1 B i j p) = linearPart e 1 (B.map φ) i j p := by
    cases p <;> simp [linearPart, apply_ite φ]
  have hc (i j q) : φ (coeffs R (R * left e 1) (right e k) i j q) =
      coeffs (R.map φ) (R.map φ * left e 1) (right e L) i j q := by
    match q with
    | none => rfl
    | some (a,b) =>
      rw [coeffs, coeffs, map_neg, map_mul, ← hw, ← hv]
      rfl
  funext z
  match z with
  | none => exact map_one φ
  | some (.inl (i,j)) =>
    change φ ((right e k * (R * left e (1 : Labels n → k)) : Rect t t k) i j) =
      (right e L * (R.map φ * left e (1 : Labels n → L)) : Rect t t L) i j
    rw [← hw, ← hr, ← Matrix.map_mul]
    rfl
  | some (.inr q) => exact map_collect φ _ _ _ _ hx hc q

end Naturality

end SEDC.Chart

end
