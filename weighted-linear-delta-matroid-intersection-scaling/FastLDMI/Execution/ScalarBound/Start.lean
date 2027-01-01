import FastLDMI.Execution.ScalarBound.Next
import FastLDMI.Execution.ScalarBound.Place
import FastLDMI.Audit.DigitSteps.Prefix

/-! # From the raw weight vector to the first digit solver call -/

namespace FastLDMI.Scaling.ScalarBound
open DigitSteps Driver Driver.Shield

variable {A B C X S : Type} {m n W b : Nat}
set_option maxHeartbeats 210000

variable {P : Routines X S m} {c : Fin m → Int}

theorem first_stage (x : X) (hn : 0 < n) (hc : ∀ i, (c i).natAbs ≤ sourceBound n W) :
    Secure (limit n W) (startup P) (x,n,c) := by
  have amp : ∀ i, (amplified n c i).natAbs ≤ peak n W := fun i => amplified_bound (hc i)
  obtain ⟨_,start,_⟩ := prep_run x c hn
  unfold startup
  refine Secure.seq (Secure.seq (prepare_range x hn hc) ?_) ?_
  · intro a k e
    obtain ⟨d,_⟩ := prep_det e start
    subst a
    exact place_range x _ hn amp
  rintro p t ⟨a,_,_,u,r,_⟩
  obtain ⟨d,_⟩ := prep_det u start
  subst a
  obtain ⟨k,h,f,_,tr,_⟩ := place_run x (reset n) (amplified n c) (k:=horizon n W)
    (fun i => fits_horizon (amp i))
  obtain ⟨d,_⟩ := place_det r tr
  subst p
  apply boot_range hn
  exact Holds.bounded (c:=c) ⟨k,h,rfl,rfl,fun i => sign_correct (f i)⟩ hn hc

end FastLDMI.Scaling.ScalarBound

