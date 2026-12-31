import Rank2.Internal.Degree
import Rank2.Internal.Displacement

/-! Deterministic finite witness sets for scalar transfers. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal
open Pencil Transfer

variable {K L : Type} [Field K] [Field L] {m d : ℕ}
  {a : Left m K} {b : Right m K} {C : Mid m K} {s : Support m} {t : Fin m → K}

section Map
variable {g : Pol m K →+* L} {f : K →+* L} {X S : Mid m L}

theorem coeff_map (hf : g.comp MvPolynomial.C = f) {I J : Type}
    (A : Matrix I J K) : (A.map MvPolynomial.C).map g = A.map f := by
  rw [← hf]; rfl

theorem moving_map (C : Mid m K) (hf : g.comp MvPolynomial.C = f)
    (hX : (scale (variableAt s t)).map g = X) :
    g.mapMatrix (moving C s t) = 1-C.map f * X := by
  rw [moving,map_sub,map_one,map_mul,RingHom.mapMatrix_apply,RingHom.mapMatrix_apply,
    hX,coeff_map hf]

theorem den_map (C : Mid m K) (hf : g.comp MvPolynomial.C = f)
    (hX : (scale (variableAt s t)).map g = X) :
    g (den C s t) = (1-C.map f * X).det := by
  rw [den,RingHom.map_det,moving_map _ hf hX]

theorem cleared_map (hf : g.comp MvPolynomial.C = f)
    (hX : (scale (variableAt s t)).map g = X) (h : Resolves (C.map f) X S) :
    (cleared C s t).map g = g (den C s t) • S := by
  rw [cleared,Matrix.map_mul,hX,← RingHom.mapMatrix_apply g,RingHom.map_adjugate,moving_map _ hf hX,
    den_map _ hf hX]
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp h.regular
  let D := 1-C.map f * X
  have e : D.adjugate = D.det • D⁻¹ := by
    calc
      _ = D⁻¹ * (D*D.adjugate) := by
        rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_adjugate,Matrix.mul_smul,Matrix.mul_one]
  rw [e,Matrix.mul_smul,← h.res_eq]
  rfl

end Map

def deltaPoint (s : Support m) (t u : Fin m → K) := masked s (u-t)

theorem deltaPoint_supported (s : Support m) (t u : Fin m → K) :
    Supported s (deltaPoint s t u) := fun _ hi => by simp [deltaPoint,masked,hi]

theorem coeff_eval (u : Fin m → K) :
    (MvPolynomial.eval u).comp MvPolynomial.C = RingHom.id K := by
  ext i; simp

theorem scale_eval (s : Support m) (t u : Fin m → K) :
    (scale (variableAt s t)).map (MvPolynomial.eval u) = scales (deltaPoint s t u) := by
  rw [scale_map,scale_field]
  congr 1
  funext i
  cases hi : s i <;> simp [variableAt,deltaPoint,masked,hi]

theorem den_eval (C : Mid m K) (s : Support m) (t u : Fin m → K) :
    MvPolynomial.eval u (den C s t) = (1-C*scales (deltaPoint s t u)).det :=
  den_map C (coeff_eval u) (scale_eval s t u)

theorem den_ne_zero (C : Mid m K) (s : Support m) (t : Fin m → K) : den C s t ≠ 0 := by
  intro he
  have h := den_eval C s t t
  have hz : scales (deltaPoint s t t) = 0 := by
    ext i j
    by_cases e : i = j <;> simp [scales,deltaPoint,masked,e]
  rw [he,map_zero,hz,Matrix.mul_zero,sub_zero,Matrix.det_one] at h
  exact zero_ne_one h

theorem regular_eval {u : Fin m → K} (h : MvPolynomial.eval u (den C s t) ≠ 0) :
    regular C (scales (deltaPoint s t u)) := by
  rw [regular,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,← den_eval]
  exact h

theorem scalar_eval (u : Fin m → K) {S : Mid m K} (h : Resolves C (scales (deltaPoint s t u)) S)
    (a : Left m K) (b : Right m K) :
    (polynomial a C b s t).map (MvPolynomial.eval u) =
      MvPolynomial.eval u (den C s t) • (a * S * b) := by
  rw [polynomial,numerator_map,scale_eval,coeff_map (coeff_eval u),
    coeff_map (coeff_eval u),coeff_map (coeff_eval u),den_eval]
  exact numerator_res _ _ _ h

def Witness (a : Left m K) (C : Mid m K) (b : Right m K) (x : Fin m → K) : Prop :=
  regular C (scales x) ∧ a * res C (scales x) * b ≠ 0

theorem Witness.not_vanishes {x : Fin m → K} (h : Witness a C b x) (hs : Supported s x)
    (t : Fin m → K) : ¬Vanishes a C b s t := fun hz =>
  h.2 (hz.atPoint x hs (of_regular h.1))

theorem witness_grid (h : ¬Vanishes a C b s t) {z : Fin d → K}
    (hz : Function.Injective z) (hd : 5 < d) :
    ∃ c : Fin m → Fin d, Witness a C b (deltaPoint s t (z ∘ c)) := by
  have hp : polynomial a C b s t () () ≠ 0 := by
    intro he
    apply h
    rw [vanishes_iff]
    apply Matrix.ext; intro i j; cases i; cases j; exact he
  have hn := mul_ne_zero (den_ne_zero C s t) hp
  obtain ⟨c,hc⟩ := grid_eval_ne _ hn hz hd
    (fun i => (den_degree i C s t).mul (polynomial_degree i C s t a b () ()))
  rw [map_mul] at hc
  have hr := regular_eval (left_ne_zero_of_mul hc)
  refine ⟨c,hr,fun he => (right_ne_zero_of_mul hc) ?_⟩
  have hh := scalar_eval (z ∘ c) (of_regular hr) a b
  rw [he,smul_zero] at hh
  exact congrFun (congrFun hh ()) ()

end Rank2.Internal
