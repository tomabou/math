import FastLDMI.Execution.ScalarBound.Start

/-! # Polynomially bounded operands throughout any complete execution -/

namespace FastLDMI.Scaling.ScalarBound
open DigitSteps Driver Driver.Shield

variable {A B C X S : Type} {m n W b : Nat}
set_option maxHeartbeats 210000

variable {P : Routines X S m} {c : Fin m → Int}

theorem refinement (hn : 0 < n) (hc : ∀ i, (c i).natAbs ≤ sourceBound n W)
    {u : Stage X S m} (h : Holds n W c u.1) :
    Secure (limit n W) (.loop (refiningCode X S m) (advanceScript P)) u := by
  refine Secure.loop (fun v => Holds n W c v.1)
    (fun _ e => ask_again hn (e.bounded hn hc)) (fun _ => advance_range hn hc) ?_ h
  intro a y k e g r
  exact (e.step g r).1

/-- No prior bound on the number of iterations is a program argument.
This holds even for arbitrary (possibly partial) digit solvers. -/
theorem program_range (x : X) (hn : 0 < n) (hc : ∀ i, (c i).natAbs ≤ sourceBound n W) :
    Secure (limit n W) (program P) (x,n,c) := by
  unfold program
  refine Secure.seq (Secure.seq (first_stage x hn hc) ?_) ?_
  · intro _ _ e
    exact refinement hn hc (booted hn hc e)
  intro _ _ _
  exact Secure.code Safe.right

end FastLDMI.Scaling.ScalarBound

