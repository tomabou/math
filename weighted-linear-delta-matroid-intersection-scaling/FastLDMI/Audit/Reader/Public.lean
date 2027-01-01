import FastLDMI.Audit.Reader.Direct

/-! At the actual prepared input, include the one access to its data
record. The visits accepted by the installed reader are unique, so
the following results apply to each of them. -/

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
    {z : BandInput d V W D K} {y : Prepared d D K}
    {v : Face d D K} {h : Curve.Balanced d} {short : d.levels*d.levels ≤ d.side}
    {s : Numeric.Service d.capacity V W K} {n : ℕ}

variable {a : Ready z y}

def received (a : Ready z y) (x : Visit (visible a) h short s) : Result (Solution d D K) :=
  ⟨x.run.value,clock x.nested ((baseInput a).text ++ x.text)⟩

theorem receive_less (a : Ready z y) (x : Visit (visible a) h short s) :
    (received a x).cost < x.billed.cost := by
  change clock x.nested ((baseInput a).text ++ x.text) < _
  have f : clock x.nested (baseInput a).text = 1 := rfl
  rw [clock_append,f,Visit.text,clock_append,x.start_time,x.suffix_time,x.retained_time]
  omega

theorem receive_calls (a : Ready z y) (x : Visit (visible a) h short s) :
    calls ((baseInput a).text ++ x.text) = [.install,.search,.build,.decode] := by
  rw [calls_append,x.ordered]
  rfl

theorem receive_report (ok : s.Valid n) (et : s.buffer = z.table) (el : s.aperture = z.lens)
    (a : Ready z y) (x : Visit (visible a) h short s) :
    physicalReader.run z y x.billed ∧ (received a x).value = x.billed.value ∧
      x.tables = Numeric.rounds s (received a x).value.request ∧
      ∃ out, Report z y.live (received a x) out := by
  have same : (visible a).Agrees y.data.base := by intro _ _ _ _ _; rfl
  obtain ⟨r,j,o,g⟩ :=
    ((seeded_exact ok et el h short a y.data.base same).2 _ _).mp x.installed
  have e : (received a x).value = x.billed.value := x.retained_value
  exact ⟨r,e,by rw [e]; exact j,o,transport g e (receive_less a x).le⟩

end BandInput.Swift.Wrapper
end
end FastLDMI.Blocking.Tree
