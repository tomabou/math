import FastLDMI.Window.Conform.Fan

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional
noncomputable section
namespace Conform
variable {V U K : Type} [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U] [Field K]
  {i j h k : V} {a b : U} {l t : ℤ} {p q r : V → ℤ} {f g : V → K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {C D : V → Prop} {m d : V → V} {e : U → V} {x y : Store V K}

theorem transposed (z : Split C C A) : Split C C Aᵀ := fun _ _ n => (z n).symm

theorem right_mul (s : Span C e) (z : Split C C A) (X : Matrix V V K) :
    (X*A).submatrix e e = X.submatrix e e * A.submatrix e e := by
  apply Matrix.transpose_injective
  simpa only [Matrix.transpose_mul,Matrix.transpose_submatrix] using
    restrict_mul s (transposed z) Xᵀ

theorem sub_congruence (s : Span C e) (z : Split C C A) (u : IsUnit A.det)
    (X : Matrix V V K) :
    (A⁻¹ᵀ * X * A⁻¹).submatrix e e =
      (A.submatrix e e)⁻¹ᵀ * X.submatrix e e * (A.submatrix e e)⁻¹ := by
  rw [right_mul s z.inverse,restrict_mul s (transposed z.inverse),← Matrix.transpose_submatrix,
    sub_inverse s z u]

theorem sub_product (s : Span C e) (z : Split C C A) (u : IsUnit A.det)
    (M : Polar.Change V K) :
    Tier.block e (Polar.basis A * M) =
      Polar.basis (A.submatrix e e) * Tier.block e M := by
  rw [block_mul s (split_basis z),sub_basis s z u]

theorem through (A X : Matrix V V K) (h k : V) (f g : V → K)
    (u : IsUnit A.det) (v : f h = 1) :
    Polar.basis (turn A h f k g) * fuse h f X =
      fuse k g (A⁻¹ᵀ * X * A⁻¹) * Polar.basis A := by
  rw [fuse,fuse,← Matrix.mul_assoc,basis_mul,turn,Matrix.mul_assoc,
    nonsing_inv_mul _ (fan_unit v),Matrix.mul_one,← basis_mul,
    Matrix.mul_assoc,basis_slide u,← Matrix.mul_assoc]

end Conform

end
end FastLDMI.Gliding
