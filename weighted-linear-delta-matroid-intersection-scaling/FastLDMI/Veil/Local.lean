import FastLDMI.Veil.Ratio

open Matrix Finset Sum
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Veil
open Arbor Polar Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {D J : Finset V} {R S : Rep V K} {T : Table V K} {r s : U} {A : Matrix V V K}
open Small Isle
variable {τ : Twig V K} {t n B : ℕ} {d : Motion.Decision V K}
open Stability
open Motion
variable {F : V → Answer V K} {Z : V → Matrix V V K} {z : Answer V K}
open Unroll
variable {s v w : List (Shade.Stamp V K)} {c : Shade.Stamp V K} {r r' : List (Event V K)}
  {X Y Z₁ : Stripe V K} {o : Event V K} {φ : Finset V → Bool}
open Shade
variable {X' Y' : Stripe V K} {L' M' : Matrix V V K}

theorem regular (u : Run P C x L r) (φ : Finset V → Bool) :
    IsUnit (forward φ r).det := by
  obtain ⟨_,_,_,u⟩ := u;exact (structure_of u φ).1

theorem sides (v : Forest P (inside C) x L) (u : Run P C x L r) (φ : Finset V → Bool) :
    Borderless (inside C) (forward φ r) := by
  obtain ⟨_,_,_,u⟩ := u
  intro i j n
  have k : pad C x.m i = pad C x.m j := (structure_of u φ).2 n
  change i ∈ C ↔ j ∈ C
  rw [← Extend.keeps v i,k,Extend.keeps v]

def middle (φ : Finset V → Bool) (r r' : List (Event V K)) (A : Matrix V V K) :=
  (forward φ r)⁻¹ * A * forward φ r'

theorem compose (u : Run P C x L r) (v : Run Q C y M r') (φ : Finset V → Bool)
    (A : Matrix V V K) :
    forward φ r * middle φ r r' A * (forward φ r')⁻¹ = A := by
  rw [middle,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (regular u φ),
    Matrix.one_mul,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (regular v φ),Matrix.mul_one]

theorem rotated (v : Solved n P Q C h q L τ z M) (a : Alt Q.mat) (k : Span (inside C) e) :
    z.rotation.submatrix e e = (diagonal C L * (diagonal C M)⁻¹).submatrix e e := by
  rw [v.rotated k,bridge,(Isle.border C L).left k,
    ← (Isle.border C M).sub_inv k (Extend.unit v.forest a),Isle.diag_sub k,Isle.diag_sub k]

theorem coincidence (a : Alt Q.mat) (w : Forest P (inside C) x L)
    (s : Solved n P Q C h q L τ z M) (u : Run P C x L r)
    (v : Run Q C z.out M r') (φ : Finset V → Bool) (d : i ∈ C) (k : j ∈ C) :
    middle φ r r' z.rotation i j =
      middle φ r r' (diagonal C L * (diagonal C M)⁻¹) i j := by
  classical
  let e := Span.subtype (inside C)
  have t : (middle φ r r' z.rotation).submatrix
      (Subtype.val : Subtype (inside C) → V) (Subtype.val : Subtype (inside C) → V) =
      (middle φ r r' (diagonal C L * (diagonal C M)⁻¹)).submatrix Subtype.val Subtype.val := by
    rw [middle,middle,(sides s.forest v φ).right e,(sides s.forest v φ).right e,
      (sides w u φ).inv.left e,(sides w u φ).inv.left e,rotated s a e]
  exact congrFun (congrFun t ⟨i,d⟩) ⟨j,k⟩


end
end FastLDMI.Veil
