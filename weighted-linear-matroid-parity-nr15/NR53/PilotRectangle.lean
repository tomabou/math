import NR53.PilotTape
import NR53.RelayTrace
import NR53.FirstScale

/-! Accumulate board cost, clock cost and the cost of the actual driver. The bound includes both initializations and the final board materialization. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm.Pilot
open Finset
variable {F X S : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j b r s t w c l : ℕ} {δ : ℝ}
  {p : Relay.Scan F}
variable {D : Driver F S} {h : History F S} {hs : I → History F S} {js : I → ℕ}

section

namespace History
variable (h : History F S)

end History

end

/-! Compare all sizes of the initialized clock to the two global rectangular limits. The source row is extra. -/
section
open Windows.Pending
variable {M N H z : ℕ}

structure Rectangle (b : Initial) (M N : ℕ) : Prop where
  pos : 0 < M
  order : M ≤ N
  rows : b.1.1 ≤ M+1
  cols : b.1.2.1 ≤ N

namespace Rectangle
variable {b : Initial} (e : Rectangle b M N)
include e

theorem area : Relay.area (boot b).1 ≤ 12*(M*N) := by
  change (b.1.1+2)*(b.1.2.1+2) ≤ _
  obtain ⟨p,t,x,y⟩ := e
  exact (Nat.mul_le_mul (show b.1.1+2 ≤ 4*M by omega)
    (show b.1.2.1+2 ≤ 3*N by omega)).trans_eq (by ring)

theorem log : overhead b.1.1 b.1.2.1 ≤ 6*logFactor N := by
  obtain ⟨p,t,x,y⟩ := e
  have u : 2*(b.1.1+b.1.2.1)+2 ≤ (N+2)^2 := by nlinarith
  have h := Launch.log_square u
  have := logFactor_pos N
  unfold overhead
  omega

theorem init : setupTime b.1.1 b.1.2.1 ≤ 60*(M*N)*logFactor N := by
  have t := e.log
  obtain ⟨p,a,x,y⟩ := e
  have l : 2*(b.1.1+b.1.2.1+2) ≤ 10*(M*N) := by
    have := Nat.le_mul_of_pos_left N p
    omega
  exact (Nat.mul_le_mul l t).trans_eq (by ring)

theorem tariff (q : 0 < s) :
    Relay.tariff (boot b).1 (2*z*s) ≤ 3*(2*z+2)*s*logFactor N := by
  change overhead b.1.1 b.1.2.1 + _ ≤ _
  have a := Nat.mul_le_mul_left (6*logFactor N) (show 1 ≤ s from q)
  have b' := Nat.mul_le_mul_left (2*z*s) (logFactor_pos N)
  have x := e.log
  nlinarith [Nat.zero_le (z*s*logFactor N)]

end Rectangle

end

end NR53.Alarm.Pilot
