import FastLDMI.Audit.MutableLease.Machine
import FastLDMI.Audit.Epoch.Complete

/-! # Recover the complete unique trace of the physical period -/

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


structure Trail (d : Curve.Sizes) (D K : Type) [Field K] [DecidableEq K] where
  log : AuditLog d.capacity (Fuel.store d.capacity) (Blocking.Tree.Ticket D d.capacity) K
  tables : MM.Result (List (Table d.capacity K))

def PeriodRun (z : BandInput d V B D K) (x : Curve.Schedule) (b : Curve.Balanced d)
    (c : Trail d D K) : Prop :=
  let i := (z.enter x b).value
  ∃ t : Scalar.accurate z.raw i.ordinary d.side d.localRank i.data,
    Run i.data (columnService x d z.table z.lens) (numericOrder d.capacity)
      (numericOrder_dense d.capacity) z.raw z.sources i.live i.color
      d.side d.levels (Fuel.store d.capacity) d.levels d.trail false
      (.delayed (hotTile (Scalar.Numeric.Mosaic.side_pos b) t)) i.labels c.log c.tables

def summary (z : BandInput d V B D K) (x : Curve.Schedule) (b : Curve.Balanced d)
    (c : Trail d D K) : SearchResult d D K :=
  let i := (z.enter x b).value
  result (numericOrder d.capacity) (numericOrder_dense d.capacity) z.raw z.sources
    i.live i.color d.side d.levels (Fuel.store d.capacity) false c.log

def receipt (z : BandInput d V B D K) (x : Curve.Schedule) (b : Curve.Balanced d)
    (c : Trail d D K) : MM.Result (BandInput.Reply d D K) :=
  EpochAudit.publish z x b (summary z x b c) c.tables

theorem PeriodRun.unique {c f : Trail d D K} (h : PeriodRun z x b c)
    (e : PeriodRun z x b f) : c = f := by
  rcases c with ⟨p,u⟩
  rcases f with ⟨q,v⟩
  obtain ⟨_,k⟩ := h
  obtain ⟨_,l⟩ := e
  obtain ⟨rfl,rfl⟩ := k.unique l
  rfl

theorem PeriodRun.physical {c : Trail d D K} (h : PeriodRun z x b c) :
    PhysicalPeriod z x b (receipt z x b c) := by
  obtain ⟨t,g⟩ := h
  exact ⟨_,_,⟨t,g.sound.1⟩,rfl⟩

theorem physical_iff :
    PhysicalPeriod z x b y ↔ ∃! c, PeriodRun z x b c ∧ y = receipt z x b c := by
  constructor
  · rintro ⟨p,r,⟨t,g⟩,rfl⟩
    obtain ⟨q,⟨a,rfl⟩,_⟩ := evaluate_iff.mp g
    have h : PeriodRun z x b ⟨q,r⟩ := ⟨t,a⟩
    exact ⟨_,⟨h,rfl⟩,fun _ u => u.1.unique h⟩
  rintro ⟨c,⟨h,rfl⟩,_⟩
  exact h.physical

end
end FastLDMI.Audit.MutableLease
