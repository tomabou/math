import Rank2.Internal.Exact

/-! Use one precomputed inverse table in arithmetic over the auxiliary
field. Extensionality is proved at the level of the entire field
structure so existing executable procedures can be reused verbatim. -/
set_option autoImplicit false
namespace Rank2.OnlineBool
variable {K : Type} [Field K]

@[instance_reducible] def shortcut (inv : K → K) (div : K → K → K)
    (hi : inv = (fun x : K => x⁻¹)) (hd : div = (fun x y : K => x/y)) : Field K :=
 { (inferInstance : Field K) with
   inv := inv
   div := div
   div_eq_mul_inv := by subst inv div; exact div_eq_mul_inv
   zpow_neg' := by subst inv; exact DivInvMonoid.zpow_neg'
   inv_zero := by subst inv; exact inv_zero
   mul_inv_cancel := by subst inv; exact fun _ h => mul_inv_cancel₀ h
   nnratCast_def := by subst div; exact DivisionRing.nnratCast_def
   ratCast_def := by subst div; exact DivisionRing.ratCast_def }

theorem shortcut_eq (inv : K → K) (div : K → K → K)
    (hi : inv = (fun x : K => x⁻¹)) (hd : div = (fun x y : K => x/y)) :
    shortcut inv div hi hd = (inferInstance : Field K) := by
  subst inv div
  rfl

end Rank2.OnlineBool

