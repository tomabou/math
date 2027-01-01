import FastLDMI.Audit.MutableLease.Epoch

/-! # The exact service clock, with setup once and all packet edits -/

open LDMI
namespace FastLDMI.Audit.MutableLease
open Blocking.Route Blocking.Route.Pipe Blocking.Route.Pipe.Memo
  Blocking.Route.Pipe.Memo.Conveyor Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Control Steps EpochAudit
noncomputable section

set_option maxHeartbeats 190000
set_option maxRecDepth 2600
set_option synthInstance.maxSize 2300

open Blocking.Tree Blocking.Tree.BandInput
open Blocking.Route.Pipe.Memo.Conveyor.Scalar.Numeric (Table columnService)
variable {V B D K : Type} [Field K] [DecidableEq K] {d : Curve.Sizes} {x : Curve.Schedule}
    {z : BandInput d V B D K} {b : Curve.Balanced d} {live : Blocking.Tree.SetOf d} {a : ℕ}
    {y : MM.Result (BandInput.Reply d D K)}

set_option maxHeartbeats 320000
set_option maxRecDepth 3400
set_option synthInstance.maxSize 2900


def remaining (z : BandInput d V B D K) (x : Curve.Schedule) (b : Curve.Balanced d)
    (c : Trail d D K) : ℕ :=
  let i := z.enter x b
  let boot := otherSetup (numericOrder d.capacity) (numericOrder_dense _) z.raw
    z.sources i.value.live i.value.color d.side d.levels (Fuel.store d.capacity) false
  let core := callWith 8 + boot + fields 8 + callWith 8 + c.log.other + produce 1
  let u := z.extract i.value c.log.fixed
  callWith 3+i.cost+callWith 12+core+callWith 3+c.tables.cost+callWith 3+u.cost+fields 5+produce 5

def initial (K : Type) [Field K] [DecidableEq K] (d : Curve.Sizes) :=
  runMicro (clearCode K (numericOrder d.capacity).axis) ()

theorem receipt_clock (z : BandInput d V B D K) (x : Curve.Schedule) (b : Curve.Balanced d)
    (c : Trail d D K) :
    (receipt z x b c).cost = remaining z x b c + (initial K d).events.length +
      c.log.charge (initial K d).value := by
  have e : z.extract (z.enter x b).value (summary z x b c) =
      z.extract (z.enter x b).value c.log.fixed := rfl
  simp only [receipt,EpochAudit.publish,remaining,e]
  simp only [summary,result,initial]
  omega

theorem period_iff (price : Scalar.Numeric.Rates x a d) (e : 0 < x.base)
    (v : z.Admitted x price.shape live) :
    z.Period x price.shape y ↔
      ∃! c, PeriodRun z x price.shape c ∧ y = receipt z x price.shape c ∧
        (initial K d).Emits ∅ (4 + 5*(numericOrder d.capacity).axis.len) ∧
        c.log.Valid (initial K d).value ∧ c.log.layers.length = d.levels ∧
        y.cost = remaining z x price.shape c + (initial K d).events.length +
          c.log.charge (initial K d).value := by
  rw [EpochAudit.exact_period price e v,physical_iff]
  constructor
  · rintro ⟨c,⟨h,rfl⟩,u⟩
    have ⟨_,g⟩ := h
    exact ⟨c,⟨h,rfl,clear_count K _,g.sound.2.1,g.sound.2.2,receipt_clock ..⟩,
      fun t p => u t ⟨p.1,p.2.1⟩⟩
  rintro ⟨c,⟨h,rfl,_⟩,_⟩
  exact ⟨c,⟨h,rfl⟩,fun _ p => p.1.unique h⟩

end
end FastLDMI.Audit.MutableLease
