import FastLDMI.Execution.ScalarBound.Find

/-! # The place is determined by signed scalar comparisons and scans -/

namespace FastLDMI.Scaling.ScalarBound
open DigitSteps Driver Driver.Shield

variable {A B C X S : Type} {m n W b : Nat}
set_option maxHeartbeats 210000

variable {P : Routines X S m} {a : Fin m → Int}

theorem place_range (x : X) (l : Int) (hn : 0 < n)
    (h : ∀ i, (a i).natAbs ≤ peak n W) :
    Secure (limit n W) (placeScript P) ((x,l),a) := by
  unfold placeScript
  refine Secure.seq (Secure.save (Secure.local_seq (measure_start _) (find hn h))) ?_
  rintro _ _ ⟨s,_,⟨_,_,_,⟨rfl,_⟩,e,_⟩,rfl,_⟩
  have fits : ∀ i, Fits (a i) (power (horizon n W)) := fun i => fits_horizon (h i)
  obtain ⟨k,t,_,_,f,_⟩ := measure_run a (k:=0) (f:=horizon n W) (by simpa using fits)
  have d : Task.Deterministic (measureLoop m) := by
    apply Task.Deterministic.loop
    exact local_det _
  obtain ⟨u,_⟩ := d e f
  subst s
  have v (i : Fin m) : (a i).natAbs ≤ width n W := by
    have := h i
    have := (split_width (W:=W) hn).1
    omega
  exact Secure.code (digits hn x l v (by simpa using t))

end FastLDMI.Scaling.ScalarBound

