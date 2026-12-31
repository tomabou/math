import Rank2.Internal.Basic

/-! Transfer numerators and specialization.  We use a polynomial identity
rather than agreement on the ground field, which may have two elements. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal
open Pencil Transfer

variable {m : ℕ} {K L R T : Type} [Field K] [Field L] [CommRing R] [CommRing T]

def scale (x : Fin m → R) : Mid m R := Matrix.diagonal fun i => x i.1

def numerator (a : Left m R) (C : Mid m R) (b : Right m R) (X : Mid m R) :
    Matrix Unit Unit R := a * X * (1-C*X).adjugate * b

theorem scale_map (f : R →+* T) (x : Fin m → R) : (scale x).map f = scale (f ∘ x) := by
  ext i j
  by_cases h : i = j <;> simp [scale,h]

theorem scale_smul (u : R) (x : Fin m → R) :
    scale (fun i => u * x i) = u • scale x :=
  Matrix.diagonal_smul u (fun i : Line m => x i.1)

theorem scale_field (x : Fin m → K) : scale x = scales x := rfl

theorem numerator_map (f : R →+* T) (a : Left m R) (C : Mid m R) (b : Right m R)
    (X : Mid m R) :
    (numerator a C b X).map f =
      numerator (a.map f) (C.map f) (b.map f) (X.map f) := by
  have e : ((1-C*X).adjugate).map f = (1-C.map f * X.map f).adjugate := by
    rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, map_sub, map_one, map_mul]
    rfl
  simp only [numerator, Matrix.map_mul, e]

theorem numerator_res (a : Left m K) (C : Mid m K) (b : Right m K)
    {X S : Mid m K} (h : Resolves C X S) :
    numerator a C b X = (1-C*X).det • (a*S*b) := by
  have e := (Matrix.isUnit_iff_isUnit_det _).mp h.regular
  have he : (1-C*X).adjugate = (1-C*X).det • (1-C*X)⁻¹ := by
    calc
      _ = (1-C*X)⁻¹ * ((1-C*X)*(1-C*X).adjugate) := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ e, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_adjugate,Matrix.mul_smul,Matrix.mul_one]
  rw [numerator, he, Matrix.mul_smul, Matrix.smul_mul, ← h.res_eq, res,
    Matrix.mul_assoc a X _]

theorem numerator_zero_iff (a : Left m K) (C : Mid m K) (b : Right m K)
    {X S : Mid m K} (h : Resolves C X S) :
    numerator a C b X = 0 ↔ a*S*b = 0 := by
  rw [numerator_res a C b h]
  exact smul_eq_zero_iff_right
    (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp h.regular))

variable {a : Left m K} {C : Mid m K} {b : Right m K} {s : Support m} {t : Fin m → K}

/-- Independent variables on s, translated by the chosen center. -/
def variableAt (s : Support m) (t : Fin m → K) (i : Fin m) : Pol m K :=
  if s i then MvPolynomial.X i - MvPolynomial.C (t i) else 0

def polynomial (a : Left m K) (C : Mid m K) (b : Right m K)
    (s : Support m) (t : Fin m → K) :=
  numerator (a.map MvPolynomial.C) (C.map MvPolynomial.C) (b.map MvPolynomial.C)
    (scale (variableAt s t))

theorem scale_variableAt (s : Support m) (t : Fin m → K) :
    (scale (variableAt s t)).map (algebraMap (Pol m K) (FunctionField m K)) =
      displacement s t := by
  rw [scale_map]
  ext i j
  by_cases h : i = j
  · subst j
    cases hs : s i.1 <;>
      simp [scale, variableAt, displacement, generic, masked, scales, liftHom, hs, FunctionField]
  · simp [displacement,scale,scales,h]

theorem vanishes_iff :
    Vanishes a C b s t ↔ polynomial a C b s t = 0 := by
  let f := algebraMap (Pol m K) (FunctionField m K)
  have h := of_regular (displacement_regular C s t)
  rw [Vanishes, ← numerator_zero_iff _ _ _ h]
  have he : (polynomial a C b s t).map f =
      numerator (a.map (liftHom m K)) (C.map (liftHom m K)) (b.map (liftHom m K))
        (displacement s t) := by
    rw [polynomial,numerator_map,scale_variableAt]
    rfl
  rw [← he, ← Matrix.map_zero f (map_zero f)]
  exact (Matrix.map_injective (IsFractionRing.injective (Pol m K) (FunctionField m K))).eq_iff

theorem Vanishes.specialize (h : Vanishes a C b s t) (f : K →+* R) (x : Fin m → R)
    (hx : ∀ i, s i = false → x i = 0) :
    numerator (a.map f) (C.map f) (b.map f) (scale x) = 0 := by
  let g : Pol m K →+* R := MvPolynomial.eval₂Hom f (fun i => x i + f (t i))
  have he : (scale (variableAt s t)).map g = scale x := by
    rw [scale_map]
    congr 1
    funext i
    cases hs : s i <;> simp [variableAt,g,hs,hx]
  have hm {I J : Type} (A : Matrix I J K) : (A.map MvPolynomial.C).map g = A.map f := by
    ext i j
    simp [g]
  have hp := congrArg (fun M => M.map g) (vanishes_iff.mp h)
  simpa only [polynomial, numerator_map, he, hm, Matrix.map_zero _ (map_zero g)] using hp

theorem Vanishes.test (h : Vanishes a C b s t) (f : K →+* L) (x : Fin m → L)
    (hx : ∀ i, s i = false → x i = 0)
    {S : Mid m L} (hr : Resolves (C.map f) (scales x) S) :
    a.map f * S * b.map f = 0 :=
  (numerator_zero_iff _ _ _ hr).mp (h.specialize f x hx)

theorem Vanishes.atPoint (h : Vanishes a C b s t) (x : Fin m → K)
    (hx : ∀ i, s i = false → x i = 0) {S : Mid m K} (hr : Resolves C (scales x) S) :
    a * S * b = 0 := h.test (RingHom.id K) x hx hr

theorem Vanishes.mono (h : Vanishes a C b s t) {s' : Support m} (hs : s' ≤ s)
    (t' : Fin m → K) : Vanishes a C b s' t' := by
  apply vanishes_iff.mpr
  apply h.specialize MvPolynomial.C (variableAt s' t')
  intro i hi
  cases he : s' i
  · simp [variableAt,he]
  · exact False.elim (Bool.false_ne_true (hi.symm.trans (Support.of_true hs he)))

end Rank2.Internal
