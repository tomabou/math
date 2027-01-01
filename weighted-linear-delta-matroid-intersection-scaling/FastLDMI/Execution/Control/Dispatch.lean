import FastLDMI.Execution.Control.Count
import FastLDMI.Execution.Control.Threshold
import FastLDMI.Numeric.Dispatch.StageExec

/-! Bounds for the actual live counts, zone and retry tests of the dispatcher, valid for every supplied node and start state. -/

namespace FastLDMI.Steps.Arithmetic
open Numeric Numeric.Machine Numeric.Dynamic Evaluation
variable {A B C : Type} {m n b a i j t u v D N R L M Q : ℕ}

open Numeric.Dispatch Numeric.Dynamic.Margin

theorem retryCode_safe {flag : Bool} (p : t ≤ n) (q : m ≤ n) :
    Safe n Engine.retryCode (flag,t,m) :=
  Safe.both (Safe.left.boolEq Safe.flag) (Safe.right.snd.lt Safe.right.fst q p)

variable {K X I : Type} {E : Engine t m I K X}

def ZoneControls (E : Engine t m I K X) (start x y : Node t m X) : Prop :=
  let w := E.window start
  (∀ z, Safe E.n (Prog.count t) (E.live z)) ∧
  Safe (spanRoom E.n) (Prog.makeZone E.n) (E.n,E.data.M,E.Q,(E.count start).out) ∧
  Safe (spanRoom E.n) Prog.checkZone (w.zone,E.data.M,w.initial,(E.count y).out) ∧
  Safe E.n Engine.retryCode (w.zone.high,(E.count x).out,(E.count y).out)

theorem dispatch_safe {s : Settings} (h : Chosen E.n D 300 s) (hM : E.data.M = s.1)
    (hQ : E.Q = s.2.2.2.2) (terms : t ≤ E.n) (start x y : Node t m X) :
    ZoneControls E start x y := by
  have cnt (z : Node t m X) : (E.count z).out ≤ E.n :=
    (Finset.card_le_univ (E.live z)).trans (by simpa using terms)
  have r : (E.window start).zone.1 ≤ E.n := floor_upper h.bound.pos (cnt start)
  refine ⟨fun z => count_safe h.bound.pos terms _,?_,?_,retryCode_safe (cnt x) (cnt y)⟩
  · rw [hM,hQ]
    exact cutoff_zone h (cnt start)
  · rw [hM]
    exact stay_safe h.bound.pos h.size (cnt start) (cnt y) r
      (by unfold spanRoom;ring_nf;omega)

end FastLDMI.Steps.Arithmetic
