import FastLDMI.Execution.ScalarBound.Refine
import FastLDMI.Execution.ScalarBound.Invariant
import FastLDMI.Global.Concrete.NoPacking

/-! # Both call kinds receive individual bounded signed integers -/

namespace FastLDMI.Scaling.ScalarBound
open DigitSteps Driver Driver.Shield

variable {A B C X S : Type} {m n W b : Nat}
set_option maxHeartbeats 210000

variable {P : Routines X S m} {p : Pending X m} {u : Stage X S m}
    {c : Fin m → Int}

theorem supplied (h : Bounded n W p) : within (limit n W) (argument p) := by
  constructor
  · change p.1.2.natAbs ≤ 16 * width n W
    have := h.mark
    omega
  intro i
  have := h.argument i
  unfold small limit
  omega

theorem boot_range (hn : 0 < n) (h : Bounded n W p) :
    Secure (limit n W) (bootScript P) p :=
  Secure.save (Secure.local_seq (argument_safe hn h) (Secure.first (supplied h)))

theorem advanced (h : Holds n W c u.1) (go : refining u = true) :
    Holds n W c (advanceStage u).1 := by
  obtain ⟨k,hk,l,e,a⟩ := h
  cases k with
  | zero => simp [refining,e] at go
  | succ k =>
    simp only [advanceStage,e,power_half]
    refine ⟨k,by omega,l,rfl,?_⟩
    intro i
    have v := a i
    rw [power_next] at v
    exact v.refine

theorem advance_range (hn : 0 < n) (hc : ∀ i, (c i).natAbs ≤ sourceBound n W)
    (h : Holds n W c u.1) (go : refining u = true) :
    Secure (limit n W) (advanceScript P) u := by
  have z := (advanced h go).bounded hn hc
  unfold advanceScript
  exact Secure.seq (Secure.local_seq (advance_safe hn (h.bounded hn hc))
    (Secure.save (Secure.local_seq (next_safe hn z) (Secure.next (supplied z)))))
    (fun _ _ _ => Secure.code (forget_safe _))

end FastLDMI.Scaling.ScalarBound

