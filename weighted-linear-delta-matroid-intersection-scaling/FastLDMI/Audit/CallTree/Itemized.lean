import FastLDMI.Audit.CallTree.Ledger
import FastLDMI.Audit.CallTree.Approved
import FastLDMI.Audit.CallTree.Provenance
import FastLDMI.Audit.CallTree.Complete

/-! # The exact bill, service list and origin of each Pulse in a public run -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global.Program
open Envelope Reduction Reduction.Physical
noncomputable section
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500
set_option maxHeartbeats 300000

variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}


variable {P : Program} {test : ZeroOracle z} {J : IntegerInput n x y K}
    {s : LDMI.Result n x y} {r : P.Transcript test n x y}

theorem origin (u : P.executes test J s r) :
    letI := test.equality
    CallTree.Recognized (CallTree.Origin (P.selected K n x y)) r.events := by
  letI := test.equality
  have d : (P.installs K n x y).Listed (CallTree.Origin (P.selected K n x y)) :=
    CallTree.installed_listed _ (shape _ (prepareDims_chosen P.positive n x y)).vertex_pos
  exact CallTree.Handler.trace_listed d r.calls u.2

open CallTree

/-- This property is derived from execution. It is never consulted
as a guard in any transition or to accept a returned value. -/
structure Transcript.Itemized (r : P.Transcript test n x y) : Prop where
  charge : r.clock = (prepareDims P.degree n x y).ticks + 1 +
    (units r.events).length + paymentTotal r.events + jobTotal r.events
  count : (jobs r.events).length ≤ (r.calls.map CallTree.allowance).sum
  services :
    letI := test.equality
    ∀ j ∈ jobs r.events, Service (P.selected K n x y) j.op
  computations :
    letI := test.equality
    ∀ q ∈ pulses r.events, Origin (P.selected K n x y) q.2

theorem itemized (a : P.executes test J s r) : r.Itemized := by
  letI := test.equality
  constructor
  · rw [Transcript.clock,ledger]
    omega
  · rw [jobs_count]
    exact (provenance a).count
  · intro j h
    obtain ⟨e,s,t⟩ := List.mem_filterMap.mp h
    have u := (provenance a).calls e s
    cases e <;> simp only [job] at t <;> cases t
    exact u
  · intro q h
    obtain ⟨e,s,t⟩ := List.mem_filterMap.mp h
    have u := origin a e s
    cases e <;> simp only [payment] at t <;> cases t
    exact u

end
end FastLDMI.Global.Program
