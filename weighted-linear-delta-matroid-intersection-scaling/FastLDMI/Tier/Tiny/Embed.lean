import FastLDMI.Tier.Tiny.Patch

/-! # Extending a local change of basis outside its block -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Tiny
open Polar Arbor Sectional Trail
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {v : Twig V K} {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


open Trial

section
variable [DecidablePred c]

def extendById (c : V → Prop) [DecidablePred c]
    (H : Matrix (Subtype c) (Subtype c) K) : Matrix V V K :=
  Matrix.of fun i j => if t : c i ∧ c j then H ⟨i,t.1⟩ ⟨j,t.2⟩ else (1 : Matrix V V K) i j

theorem extension (H : Matrix (Subtype c) (Subtype c) K) :
    Confined c (extendById c H) ∧ (extendById c H).submatrix Subtype.val Subtype.val = H := by
  constructor
  · intro i j a
    by_contra e
    exact a (dif_neg e)
  ext i j
  exact dif_pos ⟨i.property,j.property⟩

theorem confEq (h : Confined c X) (k : Confined c A)
    (r : X.submatrix (Subtype.val : Subtype c → V) (Subtype.val : Subtype c → V) =
      A.submatrix Subtype.val Subtype.val) : X = A := by
  rw [← confined_eq.mp h,← confined_eq.mp k]
  exact part_eq fun i j p q => congrFun (congrFun r ⟨i,p⟩) ⟨j,q⟩

theorem extension_unit (H : Matrix (Subtype c) (Subtype c) K) (w : IsUnit H.det) :
    IsUnit (extendById c H).det := by
  have g : extendById c H * extendById c H⁻¹ = 1 := by
    refine confEq (confined_mul (extension H).1 (extension H⁻¹).1) (confined_one c) ?_
    rw [restrict_mul (Span.subtype c) (confined_split (extension H).1),
      (extension H).2,(extension H⁻¹).2,mul_nonsing_inv _ w,restrict_one (Span.subtype c)]
  have y := congrArg Matrix.det g
  rw [det_mul,det_one] at y
  exact isUnit_of_mul_isUnit_left (y.symm ▸ isUnit_one)

end

theorem restrict_right (s : Span c e) (u : Split c c A) (E : Matrix W V K) :
    (E * A).submatrix id e = E.submatrix id e * A.submatrix e e := by
  ext i j
  symm
  refine span_sum s (fun k => E i k * A k (e j)) fun k h => ?_
  dsimp only
  rw [u.right h (s.mem j),mul_zero]

end
end FastLDMI.Tier.Tiny
