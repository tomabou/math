import FastLDMI.Execution.ScalarBound.Measure
import FastLDMI.Execution.ScalarBound.Scale

/-! # Bounding every failed and successful scan for the common place -/

namespace FastLDMI.Scaling.ScalarBound
open DigitSteps Driver Driver.Shield

variable {A B C X S : Type} {m n W b : Nat}
set_option maxHeartbeats 210000

variable {P : Routines X S m} {a : Fin m → Int}

theorem find (hn : 0 < n) (h : ∀ i, (a i).natAbs ≤ peak n W) :
    Secure (P:=P) (limit n W)
      (.loop (measuringCode m) (.localOp (advanceMeasureCode m))) (a,power 0) := by
  have e : ∀ i, (a i).natAbs ≤ width n W := fun i => by
    have := h i
    have := (split_width (W:=W) hn).1
    omega
  refine Secure.loop (fun x => ∃ k ≤ horizon n W, x = (a,power k))
    ?_ ?_ ?_ ⟨0,Nat.zero_le _,rfl⟩
  · rintro _ ⟨k,t,rfl⟩
    exact compare hn e t
  · rintro _ ⟨k,t,rfl⟩ _
    exact Secure.code (double hn a t)
  rintro _ _ _ ⟨k,t,rfl⟩ g ⟨rfl,_⟩
  have u : k < horizon n W := by
    apply Nat.lt_of_le_of_ne t
    intro v
    subst k
    rw [(measuring_false a (power (horizon n W))).mpr (fun i => fits_horizon (h i))] at g
    contradiction
  refine ⟨k+1,u,?_⟩
  rw [power_next]
  rfl

end FastLDMI.Scaling.ScalarBound

