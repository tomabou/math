import Rank2.Forest.FromInternal
import Rank2.Forest.ExposureGeneric
import Rank2.Internal.AuditCharged
import Rank2.Internal.SpinSpeed

/-! Joint assembly of the search and transfer algorithms.
The only parameter is the prime-graph solver. -/
set_option autoImplicit false
noncomputable section
namespace Rank2
open Internal Internal.Cut

theorem exposureTheory : Docket.Theory :=
  ⟨Expose.reveal, Expose.preserve, Expose.generic⟩

theorem prime_transfers
    (h : ∀ η : ℝ, 0 < η → ∀ flag : Bool, PrimeSpeed flag (Star.exponent flag η)) :
    Forest.Transfers :=
  ⟨fun η hη => witness_speed exposureTheory hη (h η hη true) (Audit.charged hη),
    fun η hη => decision_speed exposureTheory hη (h η hη false)⟩

theorem from_prime {ε : ℝ} (he : 0 < ε)
    (h : ∀ η : ℝ, 0 < η → ∀ flag : Bool, PrimeSpeed flag (Star.exponent flag η)) :
    Target ε :=
  from_internal he (prime_transfers h)

end Rank2

