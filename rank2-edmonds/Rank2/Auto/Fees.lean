import Rank2.Online.Base
import Rank2.Online.Composite
import Rank2.Online.Subset

/-! Symbolic normalization of enumeration costs. -/
set_option autoImplicit false
namespace Rank2.Online.Auto
open Listing
variable {I J : Type} [Address I] [Address J]

theorem feeFin (n : ℕ) : fee (Fin n) = 1 := rfl
theorem feeUnit : fee Unit = 1 := rfl
theorem feeBool : fee Bool = 1 := rfl
theorem feeSet (s : Finset I) : fee s = 1 := rfl
theorem feeOpt [Listing I] : fee (Option I) = fee I+1 := rfl
theorem feeProd [Listing I] [Listing J] : fee (I × J) = fee I+fee J+1 := rfl
theorem feeSum [Listing I] [Listing J] : fee (I ⊕ J) = fee I+fee J+1 := rfl

end Rank2.Online.Auto

