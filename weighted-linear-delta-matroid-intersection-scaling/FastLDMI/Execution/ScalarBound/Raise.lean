import FastLDMI.Execution.ScalarBound.Blocks

/-! # Monotonicity of a posteriori bounds -/

namespace FastLDMI.Scaling.ScalarBound
open DigitSteps

variable {A B C X S : Type} {m n W b : Nat}
set_option maxHeartbeats 210000

theorem small.weaken {a : Int} (h : small b a) (t : b ≤ n) : small n a :=
  Nat.le_trans h t

theorem binary.weaken {a c d : Int} (h : binary b a c d) (t : b ≤ n) :
    binary n a c d :=
  ⟨h.1.weaken t,h.2.1.weaken t,h.2.2.weaken t⟩

theorem permits.weaken {e : Op} (h : permits m b e) (t : b ≤ n) : permits m n e := by
  cases e with
  | add | sub | mul => exact binary.weaken h t
  | lt | le | half => exact ⟨small.weaken h.1 t,small.weaken h.2 t⟩
  | check _ z => cases z <;> exact h
  | _ => exact h

theorem within.weaken {a : Arg X m} (h : within b a) (t : b ≤ n) :
    within n a :=
  ⟨h.1.weaken t,fun i => (h.2 i).weaken t⟩

theorem bounded.weaken {P : Routines X S m} {e : Block P}
    (h : bounded b e) (t : b ≤ n) : bounded n e := by
  cases e with
  | unit => exact permits.weaken h t
  | first | next => exact within.weaken h t

end FastLDMI.Scaling.ScalarBound

