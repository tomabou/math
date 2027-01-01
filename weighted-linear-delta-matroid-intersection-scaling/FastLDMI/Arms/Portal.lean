import FastLDMI.Arms.Cover
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval

/-! # Two formal rows over an auxiliary integral domain

This is a device for the proof only. The algorithm will work with scalar
probes on the original table, and has no polynomial operations.
-/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms

noncomputable section

structure Portal (V K : Type) [Field K] where
  R : Type
  [ring : CommRing R]
  [domain : IsDomain R]
  [alg : Algebra K R]
  F : (V → K) →ₗ[K] R
  E : (V → K) →ₗ[K] R

attribute [instance] Portal.ring Portal.domain Portal.alg

namespace Portal
variable {V K : Type} [Field K] (p : Portal V K) (x y z : V → K)

def det := p.F x * p.E y - p.F y * p.E x

theorem skew : p.det x y = - p.det y x := by unfold det;ring

def left (y : V → K) : (V → K) →ₗ[K] p.R where
  toFun x := p.det x y
  map_add' u v := by simp only [det,map_add];ring
  map_smul' c u := by simp only [det,map_smul,RingHom.id_apply];simp only [Algebra.smul_def];ring

def right (x : V → K) : (V → K) →ₗ[K] p.R where
  toFun y := p.det x y
  map_add' u v := by simp only [det,map_add];ring
  map_smul' c u := by simp only [det,map_smul,RingHom.id_apply];simp only [Algebra.smul_def];ring

theorem parallel (u : p.det x z = 0) (v : p.det y z = 0) (nz : p.F z ≠ 0) :
    p.det x y = 0 := by
  apply (mul_eq_zero.mp (show p.F z * p.det x y = 0 from ?_)).resolve_left nz
  unfold det at u v ⊢
  linear_combination p.F y * u - p.F x * v

variable [Fintype V]

def row (f : V → K) : (V → K) →ₗ[K] K where
  toFun x := f ⬝ᵥ x
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _

def start (f e : V → K) : Portal V K where
  R := K
  F := row f
  E := row e

theorem start_det (f e : V → K) : (start f e).det x y = e ⬝ᵥ wedge f x y := by
  rw [wedge_dot];rfl

theorem wedge_det (f : V → K) :
    p.det z (wedge f x y) =
      algebraMap K p.R (f ⬝ᵥ x) * p.det z y - algebraMap K p.R (f ⬝ᵥ y) * p.det z x := by
  simp only [det,wedge,map_add,map_smul];simp only [Algebra.smul_def,map_neg]
  ring

end Portal
end
end FastLDMI.Arms
