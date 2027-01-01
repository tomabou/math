import FastLDMI.Audit.Reader.Run

/-! Link to the installed reader. Each visit gives one run of the
actual kit producer and supplied search. The converse recovers a
visit from every admissible installed run, in the same storage. -/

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

variable {p : Result (Solution d D K)} {m : Tables d K}

theorem Visit.installed (x : Visit v h short s) :
    v.Seeded h short s x.billed x.tables :=
  ⟨x.answer,x.trial,x.kept,x.retained,rfl⟩

theorem installed_iff :
    v.Seeded h short s p m ↔ ∃ x : Visit v h short s, p = x.billed ∧ m = x.tables := by
  constructor
  · rintro ⟨u,f,r,j,rfl⟩
    exact ⟨⟨u,m,r,f,j⟩,rfl,rfl⟩
  · rintro ⟨x,rfl,rfl⟩
    exact x.installed

theorem Visit.chart_eq (x : Visit v h short s) :
    x.parser.val = v.rebuild h short x.answer := by
  change Wire.Tagged.direct (addresses (Index d) K) (v.fromRows v.load.value.ord
      (fun i => (v.load.value.codes i).2.1)) (slotRoom h short) v.load.value.masks x.kept.labels x.kept.strip = _
  rw [v.row_ids,v.copy_codes,v.load_eq,v.kit_masks,x.retained.1,x.retained.2.1]
  rfl

/-- A caller bears only one projection to obtain the reference to
the diagonal-data record. Reading its base field is part of the
six-field snapshot. -/
def baseInput (a : Ready z y) : Straight (Face d D K) :=
  let r := read .data y.data
  ⟨{visible a with diag := r.val.base},r.text⟩

omit [DecidableEq K] in
theorem base_eq (a : Ready z y) : (baseInput a).val = visible a := rfl

def present (a : Ready z y) (A : Index d → Index d → K) : Face d D K :=
  {visible a with diag := A}

theorem installed_cost (a : Ready z y) (A : Index d → Index d → K) :
    (present a A).load = publicSetup z y := by
  rw [Face.load_eq]
  rfl

theorem front_limit (a : Ready z y) {A : Index d → Index d → K}
    (x : Visit (present a A) h short s) :
    clock x.nested x.start.text < cpuTime z y x.answer := by
  have b : x.nested .install = (publicSetup z y).cost :=
    congrArg Result.cost (installed_cost a A)
  have j : x.nested .search = x.answer.cost := rfl
  rw [x.start_time,b,j,cpuTime]
  omega

theorem base_limit (a : Ready z y) (x : Visit (visible a) h short s) :
    clock x.nested ((baseInput a).text ++ x.start.text) < cpuTime z y x.answer := by
  have f : clock x.nested (baseInput a).text = 1 := rfl
  have b : x.nested .install = (publicSetup z y).cost :=
    congrArg Result.cost (installed_cost a y.data.base)
  have j : x.nested .search = x.answer.cost := rfl
  rw [clock_append,f,x.start_time,b,j,cpuTime]
  omega

end BandInput.Swift.Wrapper
end
end FastLDMI.Blocking.Tree
