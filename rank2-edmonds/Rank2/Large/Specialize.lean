import Rank2.Large.Measure

/-! Specialize a generic upper bound to any regular point, over any
field extension. Clear only the common denominator of the resolvent. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Finset Module Run Code Transfer Pencil

variable {m n : ℕ} {I J T K F : Type} [Field K] [Field F]
  [Fintype I] [Fintype J] [Fintype T] [DecidableEq T]

theorem unit_rank (A : Matrix I J K) (u : Kˣ) : ((u : K) • A).rank = A.rank := by
  classical
  have h (a : K) (B : Matrix I J K) : (a • B).rank ≤ B.rank := by
    have he : (a • (1 : Matrix I I K))*B = a • B := by rw [Matrix.smul_mul,Matrix.one_mul]
    rw [← he]
    exact rank_mul_le_right ..
  apply Nat.le_antisymm (h _ _)
  simpa only [smul_smul,Units.inv_mul,one_smul] using h (u⁻¹ : Kˣ) ((u : K) • A)

def numerator {R : Type} [CommRing R] (L : Matrix I T R) (C X : Matrix T T R)
    (B : Matrix T J R) := L * (X * (1-C*X).adjugate) * B

omit [Fintype I] [Fintype J] in
theorem map_numerator {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    (L : Matrix I T R) (C X : Matrix T T R) (B : Matrix T J R) :
    (numerator L C X B).map f = numerator (L.map f) (C.map f) (X.map f) (B.map f) := by
  have h : ∀ A : Matrix T T R, A.adjugate.map f = (A.map f).adjugate := f.map_adjugate
  simp only [numerator,Matrix.map_mul,h,Matrix.map_sub _ (map_sub _),
    Matrix.map_one _ (map_zero _) (map_one _)]

theorem numerator_rank {C X : Matrix T T K} (h : regular C X)
    (L : Matrix I T K) (B : Matrix T J K) :
    (numerator L C X B).rank = (L * res C X * B).rank := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp h
  rw [res,Matrix.nonsing_inv_apply _ hd,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.smul_mul,unit_rank]
  rfl

def response (L : Matrix I (Line m) K) (C : Matrix (Line m) (Line m) K)
    (R : Matrix (Line m) J K) (S : Finset (Fin m)) :=
  let f := liftHom m K
  (L.map f * res (C.map f) (displacement (boolSet S) (0 : Fin m → K)) * R.map f).rank

theorem response_specialize (L : Matrix I (Line m) K) (C : Matrix (Line m) (Line m) K)
    (R : Matrix (Line m) J K) {S : Finset (Fin m)} (f : K →+* F)
    {x : Fin m → F} (hx : Within S x) (hr : regular (C.map f) (scales x)) :
    (L.map f * res (C.map f) (scales x) * R.map f).rank ≤ response L C R S := by
  let X := displacementPol (boolSet S) (0 : Fin m → K)
  let e : Pol m K →+* F := MvPolynomial.eval₂Hom f x
  have he : X.map e = scales x := by
    ext i j
    by_cases h : i = j
    · subst j
      by_cases hi : i.1 ∈ S
      · simp [X,displacementPol,boolSet,e,masked,scales,hi]
      · simp [X,displacementPol,boolSet,e,masked,scales,hi,hx i.1 hi]
    · simp [X,displacementPol,scales,h]
  have hv {I J : Type} (A : Matrix I J K) : (A.map MvPolynomial.C).map e = A.map f := by
    ext i j; simp [e]
  have hh := specialization_le
    (numerator (L.map MvPolynomial.C) (C.map MvPolynomial.C) X (R.map MvPolynomial.C)) e
  rw [map_numerator,hv,hv,hv,he,numerator_rank hr,fracRank,map_numerator] at hh
  unfold X at hh
  rw [disp_fraction] at hh
  let g := liftHom m K
  change _ ≤ (numerator (L.map g) (C.map g) (displacement (boolSet S) 0) (R.map g)).rank at hh
  rwa [numerator_rank (displacement_regular C (boolSet S) 0)] at hh

end Rank2.Large
