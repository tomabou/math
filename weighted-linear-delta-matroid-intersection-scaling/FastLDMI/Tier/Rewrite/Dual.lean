import FastLDMI.Tier.Rewrite.Duo

/-! # The basis of a rebuilt real pair -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Rewrite
open Polar Arbor Sectional
noncomputable section
variable {V U I K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq U] [Fintype U] [DecidableEq I] [Fintype I]
  {C E : V → Prop} {a : U → V} {f : V → K} {l t : ℤ}
  {h i j b : V} {h₀ h₁ h₂ : U} {u : Store V K} {x : Bed V K}
  {P Q P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {o o' p q w : V → ℤ} {L B J : Matrix V V K} {c : V → Twig V K} {y : Twig V K}
  {J₀ : Finset U} {D : Finset V}

variable {S : Selection V K}

open Traverse
variable {d : Axis V} {z : Traverse.State V K} {θ : V → V}
  {H₀ : Matrix V V K} {O : Polar.Change V K}
  {G : Batch.Deck V K}


theorem dual (L : Matrix V V K) (u : IsUnit L.det) :
    turn K univ * basis L * turn K univ = basis (L⁻¹)ᵀ := by
  have t : turn K (univ : Finset V) = fromBlocks
      (0 : Matrix V V K) (1 : Matrix V V K) (1 : Matrix V V K) 0 := by
    ext i j
    change (1 : Polar.Change V K) (Polar.changeAt univ i) j = _
    cases i <;> cases j <;> simp [Polar.changeAt,one_apply]
  have e : ((L⁻¹)ᵀ)⁻¹ᵀ = L := by
    rw [← transpose_nonsing_inv,Matrix.nonsing_inv_nonsing_inv _ u,transpose_transpose]
  simp [t,Polar.basis,fromBlocks_multiply,e]

theorem dual_unit (L : Matrix V V K) (u : IsUnit L.det) : IsUnit (L⁻¹)ᵀ.det := by
  rw [det_transpose]
  have x := congrArg Matrix.det (nonsing_inv_mul _ u)
  rw [det_mul,det_one] at x
  exact IsUnit.of_mul_eq_one _ x

theorem as_basis (u : IsUnit L.det) (X : Matrix V V K) :
    screen L X = slide (Table.inBasis L (-X)) * basis L := by
  exact basis_slide u _

theorem inBasis_inv (u : IsUnit L.det) (B : Matrix V V K) :
    Table.inBasis L (Lᵀ * B * L) = B := by
  have v : (L⁻¹)ᵀ * Lᵀ = 1 := by rw [←transpose_mul,mul_nonsing_inv _ u,transpose_one]
  rw [Table.inBasis,← Matrix.mul_assoc,←Matrix.mul_assoc,v,Matrix.one_mul,
    Matrix.mul_assoc,mul_nonsing_inv _ u,Matrix.mul_one]

def backing (L B : Matrix V V K) := -(Lᵀ * B * L)

theorem backing_alt (L : Matrix V V K) (a : Alt B) : Alt (backing L B) := by
  unfold backing
  apply alt_neg
  apply Star.alt_of_quad
  intro v
  rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,
    transpose_transpose,Star.alternating a]

theorem sub_backing (s : Span C a) (t : Split C C L) (B : Matrix V V K) :
    (backing L B).submatrix a a =
      backing (L.submatrix a a) (B.submatrix a a) := by
  have w : Borderless C L := t
  change -((Lᵀ * B * L).submatrix a a) = _
  rw [w.right s,restrict_mul s t.symm]
  rfl

theorem contact (s : Span C a) (t : Split C C L) (u : IsUnit (L.submatrix a a).det)
    (B : Matrix V V K) :
    B.submatrix a a = Table.inBasis (L.submatrix a a) (-((backing L B).submatrix a a)) := by
  rw [sub_backing s t,backing,neg_neg,inBasis_inv u]

theorem pair_map (s : Span C a) (e : Atom P Y C M L J)
    (y : Pair (P.plain L) C h q J B H₀) :
    block a M = slide (H₀.submatrix a a) * basis (B.submatrix a a) := by
  have p : J.submatrix a a = B.submatrix a a := Matrix.ext fun i j =>
    y.read _ _ (s.mem i) (s.mem j)
  rw [e.coord s,as_basis (y.unit s),y.contact s,←p]
  rfl

end
end FastLDMI.Tier.Rewrite
