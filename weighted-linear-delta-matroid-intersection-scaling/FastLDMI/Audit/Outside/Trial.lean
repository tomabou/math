import FastLDMI.Audit.Outside.Demand
import FastLDMI.Audit.Reader.Trial

/-!
# The installed reader's trial

The trial below is the one in the physical reader wrapper, with the
installed service. It retains exactly the original data for parsing and
keeps the original table sequence with its original charge. Only the
annotation of the retained CPU charge can decrease.
-/
namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result)
open Control Numeric Numeric.Power
noncomputable section

namespace BandInput.Swift.Wrapper
open Lite Wire.Tagged
set_option synthInstance.maxSize 2600

variable {V W D K : Type} [Field K] [DecidableEq K] {d : Curve.Sizes}
    {v : Face d D K} {h : Curve.Balanced d} {short : d.levels*d.levels ≤ d.side}
    {s : Numeric.Service d.capacity V W K}

theorem Visit.once (x : Visit v h short s) :
    ∃! a : Answer d D K,
      Hardware.Once.Pull.Execute v.diag v.kit.value.names (v.pilot h short) (v.port h short s)
        (Fuel.store d.capacity) d.trail v.labels x.answer.value.1.answer a x.tables ∧
      a.value = x.answer.value ∧ a.cost ≤ x.answer.cost ∧ ({x.kept with cpu := a.cost} : ResidentStore d D K).Represents v a := by
  have t := (v.begin_iff h short _ _ _).mp x.trial
  obtain ⟨a,b,e,l⟩ := Hardware.Once.Pull.delivered t
  refine ⟨a,⟨b,e,l,?_⟩,fun y j => (j.1.unique b).2.1⟩
  have f := x.retained
  simp only [ResidentStore.Represents,e]
  exact ⟨f.1,f.2.1,f.2.2.1,trivial⟩

end BandInput.Swift.Wrapper
end
end FastLDMI.Blocking.Tree
