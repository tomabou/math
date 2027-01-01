import FastLDMI.Audit.Whole.Splice

/-! # The seven boundary events agree with the original execution order -/

namespace FastLDMI.Whole
open Scaling.DigitSteps
set_option maxHeartbeats 230000

variable {A B C D E X S : Type} {m : ℕ} {P : Scaling.Routines X S m}


/-- Exact list equality with the sequence and pair constructors in
`LDMI.Execution`. In particular, both projections precede the inner
computation and the pair is written only after the inner return. -/
theorem join_matoya (P : Scaling.Routines X S m) (a : LDMI.Execution (E × B))
    (c : LDMI.Execution C) (b : LDMI.Execution D) :
    let left := LDMI.Execution.single a.value.1 .project
    let right := LDMI.Execution.single a.value.2 .project
    join a.trace (shell P c.trace) b.trace =
      shell P (a.seq ((left.pair (right.seq c)).seq b)).trace := by
  simp [join,shell,LDMI.Execution.seq,LDMI.Execution.single,LDMI.Execution.pair,
    List.append_assoc]

end FastLDMI.Whole
