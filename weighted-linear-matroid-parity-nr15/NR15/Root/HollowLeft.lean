import NR15.Root.BayWing

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hollow
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I O J : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I] [Fintype J]
    [Fintype O] {K B : Matrix I I F} {S T U Q R : Finset I}
    {f g h x y a b p z : I → F} {r : F} {i k : I}
    {v : J → I → F} {u : O → I → F} {d : J → F} {H : Matrix O J F}

theorem inv_mul (r : Nonsingular K Q) :
    (Schur.block K Q)⁻¹ * Schur.block K Q = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (regular_iff.mp (nonsingular_iff.mp r)))

theorem line (r : Nonsingular K Q) (i : I) (l : ↥Q) :
    (Schur.left K Q * Schur.block K Q) i l = K i l.val := by
  rw [Schur.left,Matrix.mul_assoc,inv_mul r,Matrix.mul_one]
  rfl

def shiftAt (K : Matrix I I F) (Q : Finset I) (i : I) :=
  -Schur.extend Q (Schur.left K Q i)

theorem shiftAt_on (K : Matrix I I F) (Q : Finset I) (i : I) :
    On Q (shiftAt K Q i) := by
  intro j n
  rw [shiftAt,Pi.neg_apply,extend_on _ _ _ n,neg_zero]

theorem shiftAt_value (K : Matrix I I F) (Q : Finset I) (i j : I) :
    link K (axis F i + shiftAt K Q i) (axis F j) =
      K i j - (Schur.left K Q * Schur.rows K Q) i j := by
  rw [link,add_dotProduct,axis_dot,shiftAt,neg_dotProduct,sub_eq_add_neg,
    dotProduct_comm _ (K *ᵥ axis F j),cast_dot]
  change (K i ⬝ᵥ axis F j) + _ = _
  rw [dot_axis,dotProduct_comm _ (Schur.left K Q i)]
  congr 2
  exact sum_congr rfl fun l _ => by
    change Schur.left K Q i l * (K l.val ⬝ᵥ axis F j) = _
    rw [dot_axis]; rfl

theorem on_zeros (w : Alt K) (c : ∀ i ∈ S, link K x (axis F i) = 0)
    (p : On S y) : link K x y = 0 := by
  rw [link,w.skew]
  have g (i) (m : i ∈ S) : (K *ᵥ x) i = 0 := by
    have h := c i m
    rwa [link,w.skew,axis_dot,neg_eq_zero] at h
  rw [dot_on (b:=0) p g,dotProduct_zero,neg_zero]

end NR15.Root.Hollow
