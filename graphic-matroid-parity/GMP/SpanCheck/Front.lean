import GMP.SpanCheck.Selection
import GMP.Screen.Bound

/-!
# An executable spanning-forest certificate in either order

The check can be composed with any continuation. On a miss we still
return the original graph and the feasible candidate. The two extra
events in the bound pay for dispatch on either outcome.
-/

namespace GMP.SpanCheck

open GMP.Execution GMP.Screen

/-- Use increasing labels when `up` is true, decreasing labels otherwise. -/
def front (up : Bool) : P GMP.Input (Screen.Answer × Bool) :=
  .output (.pipe (select up) inspectAll) (.split (.split .fst .snd) .arg)

variable {n m : ℕ}

theorem front_result (up : Bool) (G : Instance (Fin n) (Fin m)) :
    let z := (front up).eval (GMP.encode G)
    let w := run (select up) (GMP.encode G)
    z.1.1 = (GMP.encode G,w.1.2.2) ∧
      (z.1.2 = true ↔ Spans G (decode m w.1.2.2)) ∧
      z.2.length + 2 ≤ 2 * Screen.overhead n m := by
  obtain ⟨env,⟨J,snap⟩,price⟩ := select_spec G up
  obtain ⟨same,hit,cost⟩ := inspect_spec _ env snap
  have budget : 2 * Screen.overhead n m =
      (15+10*n+98*m+28*m*Time.width n) + (1+m*(44+28*Time.width n)) + 3 +
        (45+10*n+68*m) := by unfold Screen.overhead; ring
  change (run (front up) (GMP.encode G)).1.1 = _ ∧
    ((run (front up) (GMP.encode G)).1.2 = true ↔ _) ∧
    (run (front up) (GMP.encode G)).2 + 2 ≤ _
  simp only [front,run_output,run_pipe,Transfer.run,Cost.bind,same,env,snap.1,decode_mask]
  exact ⟨trivial,hit,by omega⟩

theorem front_spec (up : Bool) (G : Instance (Fin n) (Fin m)) :
    ∃ J : Finset (Fin m), G.Feasible J ∧
      (∃ b : Bool, (b = true ↔ Spans G J) ∧ (b = true → G.Maximum J) ∧
        ((front up).eval (GMP.encode G)).1 = ((GMP.encode G,GMP.mask J),b)) ∧
      ((front up).eval (GMP.encode G)).2.length + 2 ≤ 2 * Screen.overhead n m := by
  obtain ⟨_,⟨J,bits,c,h⟩,_⟩ := select_spec G up
  obtain ⟨same,hit,cost⟩ := front_result up G
  rw [bits] at same
  rw [bits,decode_mask] at hit
  refine ⟨J,h.feasible,⟨_,hit,fun yes => optimum h.feasible (hit.mp yes),?_⟩,cost⟩
  exact Prod.ext same rfl

end GMP.SpanCheck
