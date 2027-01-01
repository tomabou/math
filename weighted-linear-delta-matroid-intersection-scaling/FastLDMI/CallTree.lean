import FastLDMI.Audit.CallTree.Itemized
import FastLDMI.Audit.CallTree.Recursive
import FastLDMI.TS2.Plant.Supply
import FastLDMI.Blocking.Pipe.Tier.LitePhysical

/-! # The full algorithm with nested digit and physical command executions

The same result and clock are obtained by erasure to `Program.Physical`.
The ordered transcript includes both the call tree and a full expansion of
the physical action interpreter down to individual local `Pulse` computations
and typed service invocations from the fixed implementation.
-/

namespace FastLDMI
open LDMI LDMI.Check Global.Concrete Blocking.Tree.BandInput

/-- One choice of finite settings for all fields and dimensions. The
transcript is unique and its clock is itemized on the actual returned run. -/
theorem integer_five_halves_transcript (ε : ℝ) (hε : 0 < ε) :
    ∃ a : Settings Swift.physicalReader TS2.Plant.code TS2.Plant.valid, ∃ C : ℝ, 0 < C ∧
    ∀ (K : Type) [Field K] (z : K → Bool) (test : ZeroOracle z)
      (n x y : ℕ) (J : IntegerInput n x y K), IsSkew J →
      (∀ s t, (compiled a).Physical test J s t ↔
        ∃ r, (compiled a).executes test J s r ∧ t = r.clock) ∧
      (∃! o : LDMI.Result n x y × (compiled a).Transcript test n x y,
        (compiled a).executes test J o.1 o.2) ∧
      ∀ s r, (compiled a).executes test J s r →
        IntegerSpec J s ∧ r.Itemized ∧
        (r.clock : ℝ) ≤ C * ((n + x + y + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2 + ε) *
          Real.log (2 + (maxWeight J : ℝ)) := by
  obtain ⟨a,C,g,q⟩ := Global.Program.transcript_optimizes
    Swift.physicalReader Swift.physicalReader_ok TS2.Plant.code TS2.Plant.valid hε
  refine ⟨a,C,g,?_⟩
  intro K _ z test n x y J h
  obtain ⟨u,v,w⟩ := q.2.2 K z test n x y J h
  refine ⟨u,v,?_⟩
  intro s r t
  obtain ⟨valid,bound⟩ := w s r t
  exact ⟨valid,Global.Program.itemized t,bound⟩

end FastLDMI
