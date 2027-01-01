import FastLDMI.Audit.Reader.Calls

/-! Every concrete direct-reader invocation is matched, including the
request record, returned tables and all four nested commands. -/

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

variable {A : Index d → Index d → K} {p q : Result (Solution d D K)}

theorem transport {live : SetOf d} {out : z.Log live}
    (t : Report z live p out) (a : q.value = p.value) (b : q.cost ≤ p.cost) :
    Report z live q out := by
  refine ⟨t.solved,t.ordered,?_,?_,?_,?_,?_,b.trans t.time⟩
  · rw [a]; exact t.choice
  · rw [a]; exact t.colors
  · rw [a]; exact t.runs
  · rw [a]; exact t.fresh
  · rw [a]; exact t.volume

theorem nested_match (ok : s.Valid n) (et : s.buffer = z.table) (el : s.aperture = z.lens)
    (f : physicalReader.run z y p) (a : Ready z y) (j : (visible a).Agrees A)
    (x : Visit (present a A) h short s) :
    Matches x z y ∧ p = x.billed := by
  have e : s.value = z.raw := by
    simp only [Numeric.Service.value,et,el]
    rfl
  obtain ⟨u,b,t,r,i,l,g⟩ := f
  have d := ((visible a).front_local h short _ _ _ A j).mpr (r.visible_run ok e h short a)
  have k := ((present a A).begin_iff h short _ _ _).mp x.trial
  have c : u = x.answer := (Hardware.Session.unique d k).1
  subst u
  have u := parser_match a x i
  subst b
  have b := reader_match a x et el l
  subst t
  exact ⟨⟨installed_cost a A,r,i,l⟩,g.trans (visit_match a x).symm⟩

structure Refines (z : BandInput d V W D K) (y : Prepared d D K)
    (p : Result (Solution d D K)) (x : Visit v h short s) : Prop where
  actions : calls x.text = [.install,.search,.build,.decode]
  children : Matches x z y
  bill : p = physicalValue z y x.answer (x.projected z) x.reader.val
  returns : x.run.value = p.value
  numeric : x.tables = Numeric.rounds s p.value.request
  cpu : clock x.nested x.start.text < cpuTime z y x.answer
  next : clock x.nested x.suffix < (x.projected z).cost + x.reader.val.cost + 200
  clocked : x.run.cost = clock x.nested x.text
  less : x.run.cost < p.cost
  certified : ∃ out, Report z y.live p out ∧ Report z y.live x.run out

theorem Refines.original {x : Visit v h short s} (t : Refines z y p x) :
    physicalReader.run z y p :=
  ⟨x.answer,x.projected z,x.reader.val,t.children.2.1,
    t.children.2.2.1,t.children.2.2.2,t.bill⟩

end BandInput.Swift.Wrapper
end
end FastLDMI.Blocking.Tree
