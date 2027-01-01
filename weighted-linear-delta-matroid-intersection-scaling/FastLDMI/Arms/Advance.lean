import FastLDMI.Arms.Pencil

/-! # Crossing one region with the two formal rows -/
open Matrix Finset LDMI
open MvPolynomial (C)
open scoped Matrix
namespace FastLDMI.Arms

noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {h : V → V}
    {B : Matrix V V K} {s t : Finset V} {f g : V → K}
    {X A : Site V K} {L M P : List (Site V K)}

def packets (h : V → V) (s : Finset V) : Finset (Finset V) := by
  classical
  exact univ.filter (Packet h s)

omit [DecidableEq V] in
@[simp] theorem mem_packets : t ∈ packets h s ↔ Packet h s t := by
  classical
  simp [packets]

namespace Portal

variable (p : Portal V K) (h : V → V) (B : Matrix V V K) (X : Site V K)

def move (l : (V → K) →ₗ[K] p.R) :
    (V → K) →ₗ[K] MvPolynomial (Finset V) p.R where
  toFun x := C (l x) +
    flow (packets h X.zone) (fun q => l (echo B q X.normal)) *
      C (algebraMap K p.R (B X.pivot ⬝ᵥ x))
  map_add' x y := by simp only [map_add,dotProduct_add,mul_add];ring
  map_smul' a x := by
    simp only [map_smul,dotProduct_smul,RingHom.id_apply]
    simp only [smul_eq_mul,Algebra.smul_def,MvPolynomial.algebraMap_apply,map_mul]
    ring

def advance : Portal V K where
  R := MvPolynomial (Finset V) p.R
  F := p.move h B X p.F
  E := p.move h B X p.E

theorem advance_F (x : V → K) :
    (p.advance h B X).F x =
      pencil (packets h X.zone) (p.F x) (fun q =>
        p.F (echo B q X.normal) * algebraMap K p.R (B X.pivot ⬝ᵥ x)) :=
  flow_one _ _ _ _

theorem advance_det (x y : V → K) :
    (p.advance h B X).det x y =
      pencil (packets h X.zone) (p.det x y) (fun q =>
        p.det (echo B q X.normal) (wedge (B X.pivot) x y)) := by
  simp_rw [wedge_det]
  exact flow_det _ _ _ _ _ _ _ _ _

end Portal
end
end FastLDMI.Arms
