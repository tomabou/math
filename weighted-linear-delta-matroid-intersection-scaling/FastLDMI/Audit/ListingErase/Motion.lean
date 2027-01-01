import FastLDMI.Execution.Steps.Dispatch
import FastLDMI.Global.Sprint.Machine

/-! # Supplying the actual scalar-walk interpreter for the high motion service

The choices in Arbor.replace, allStarts and the clash search are specification
functions of indexed array programs. The evaluator below only calls runMicro
on their concrete two-step composition. Even the argument of retouch is the
result of the event-generating interpretation. -/

namespace FastLDMI.Audit.ListingErase
open LDMI Global Global.Sprint Numeric
noncomputable section
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 360000
set_option maxRecDepth 3400
set_option linter.unusedSectionVars false

variable {T I W K A B : Type} [Field K] [DecidableEq K]
  [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [DecidableEq W]
  {n : ℕ} {f : A → B}

/-- The clock is the number of emitted events. The invocation itself
adds one jump, just as for the existing metered interpreter. -/
def interpret (c : Micro.Code K n f) (x : A) :=
  let r := Steps.runMicro c x
  Pulse.invoke ⟨r.value,r.events.length⟩

theorem interpret_eq (c : Micro.Code K n f) (x : A) :
    interpret c x = Pulse.eval c x := by
  obtain ⟨v,t⟩ := Steps.micro_exact c x
  simp only [interpret,v,t]
  rfl

def sweep (t : Axis T) (a : Axis W) (v : Axis (Axes T I)) (β : MM.Bank)
    (x : Work T I K W) := do
  let y ← interpret (runTwo t a v K) x
  retouch v β y

theorem sweep_eq (t : Axis T) (a : Axis W) (v : Axis (Axes T I)) (β : MM.Bank) :
    sweep (K:=K) t a v β = Sprint.run t a v β := by
  funext x
  simp only [sweep,Sprint.run,interpret_eq]

open Pulse

def high (t : Axis T) (a : Axis W) (v : Axis (Axes T I)) (i : T)
    (β : MM.Bank) (s : Sprint.Input T I K W) : Pulse (Sprint.Output T I K W) := do
  let f ← Pulse.fst s
  let p ← Pulse.snd s
  let G ← Pulse.fst p
  let δ ← Pulse.snd p
  let B ← ref f.tree
  let g ← ref f.grid
  let x ← ref f.live
  let q ← ref x.snap
  let U ← ref q.tree
  let y ← ref x.active
  let P ← ref f.chosen
  let r ← ref B.pos
  let w ← Pulse.join y P
  let u ← Pulse.join r w
  let j ← Pulse.join U u
  let z ← Pulse.join j G
  combine (sweep t a v β z) (Sweep.doubled a v B i δ g)

theorem high_eq (t : Axis T) (a : Axis W) (v : Axis (Axes T I)) (i : T)
    (β : MM.Bank) :
    high (K:=K) t a v i β = Sprint.execute t a v i β := by
  funext s
  simp only [high,Sprint.execute,sweep_eq]

end
end FastLDMI.Audit.ListingErase
