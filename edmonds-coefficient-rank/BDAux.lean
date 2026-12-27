import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Polynomial.Monomial

/-! # An infinite auxiliary field built over every input field -/

set_option autoImplicit false
noncomputable section
namespace BoundedRank

abbrev Aux (F : Type) [Field F] := FractionRing (Polynomial F)

def constants (F : Type) [Field F] : F →+* Aux F :=
  (algebraMap (Polynomial F) (Aux F)).comp Polynomial.C

theorem infiniteAux (F : Type) [Field F] : Infinite (Aux F) :=
  Infinite.of_injective _ (IsFractionRing.injective (Polynomial F) (Aux F))

end BoundedRank
