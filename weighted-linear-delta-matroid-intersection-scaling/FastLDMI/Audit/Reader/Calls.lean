import FastLDMI.Audit.Reader.Installed

/-! Compare the actual four calls with the ones appearing in Direct.
`projected` is a logical interpretation of delayed handles. It occurs
only in the specification; the parser passes its chart directly to
the decoder. -/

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

def Visit.projected (x : Visit v h short s) (z : BandInput d V W D K) :=
  Wire.Translation.project (interpret z.raw).chart x.parser.val

variable {A : Index d → Index d → K} {b : Result (Plot d D K)} {t : Result (Display d D K)}

theorem parser_match (a : Ready z y) (x : Visit (present a A) h short s)
    (g : directBuilder.run z y x.answer.value.2 b) : b = x.projected z := by
  rw [Visit.projected,x.chart_eq]
  exact rebuild_eq h short a x.answer g

theorem reader_match (a : Ready z y) (x : Visit (present a A) h short s)
    (et : s.buffer = z.table) (el : s.aperture = z.lens)
    (g : decoder.run z y (x.projected z).value t) : t = x.reader.val := by
  have j : Resident x.parser.val.value := by
    rw [x.chart_eq]
    exact resident (visible a).boardZone (slotRoom h short) (blocks y) y.labels x.answer.value.2
  change t = (visible a).readout h short s.buffer s.aperture x.parser.val.value
  rw [et,el,readout_eq h short a j]
  obtain ⟨_,_,rfl⟩ := g
  rfl

def Matches (x : Visit v h short s) (z : BandInput d V W D K) (y : Prepared d D K) :=
  x.start.val.input.load = publicSetup z y ∧
  Path z y x.answer ∧
  directBuilder.run z y x.answer.value.2 (x.projected z) ∧
  decoder.run z y (x.projected z).value x.reader.val

private theorem eq_result {B : Type} {r q : Result B}
    (v : r.value = q.value) (w : r.cost = q.cost) : r = q := by
  cases r;cases q;congr

theorem visit_match (a : Ready z y) (x : Visit (present a A) h short s) :
    x.billed = physicalValue z y x.answer (x.projected z) x.reader.val := by
  have e : x.nested .install = (publicSetup z y).cost :=
    congrArg Result.cost (installed_cost a A)
  have g : x.kept.decision = x.answer.value.1 := x.retained.2.2.1
  apply eq_result
  · change (⟨x.kept.decision,x.reader.val.value.choice,x.reader.val.value.color⟩ :
        Solution d D K) = _
    rw [g];rfl
  rw [x.retained_time,e]
  rfl

end BandInput.Swift.Wrapper
end
end FastLDMI.Blocking.Tree
