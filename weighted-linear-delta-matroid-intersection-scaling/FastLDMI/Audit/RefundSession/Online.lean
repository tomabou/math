import FastLDMI.Audit.RefundSession.PublicFace

/-! # Lifting the audit to the exact CPU cost of Swift.Online -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result)
open Control Numeric Numeric.Power Lite.Hardware
open Lite.Direct Lite.Direct.Refund Lite.Direct.Refund.Sessions
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3400
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 320000
namespace BandInput.Swift

variable {V W D K : Type} [Field K] [DecidableEq K] {d : Curve.Sizes}
    {z : BandInput d V W D K} {y : Prepared d D K} {c : Builder} {r : Decoder}
    {p : Result (Solution d D K)} {s : Numeric.Service d.capacity V W K}
    {h : Curve.Balanced d} {short : d.levels*d.levels ≤ d.side} {a : Ready z y}
    {m : Result (List (Numeric.Table d.capacity K))}
    {j : Lite.Direct.Workspace (Label d)} {t u : Account (Label d)}

/-- Add the installation, the builder, decoder and existing overheads. These
    are the same costs used by `physicalValue`. -/
def FullReport (c : Builder) (r : Decoder) (z : BandInput d V W D K) (y : Prepared d D K)
    (s : Numeric.Service d.capacity V W K) (h : Curve.Balanced d)
    (short : d.levels*d.levels ≤ d.side) (a : Ready z y)
    (p : Result (Solution d D K)) (m : Result (List (Numeric.Table d.capacity K)))
    (j : Lite.Direct.Workspace (Label d)) (t : Account (Label d)) :=
  ∃ x b e f, (visible a).DirectoryReport h short ((visible a).port h short s) x m j f ∧
    c.run z y x.value.2 b ∧ r.run z y b.value e ∧ p = physicalValue z y x b e ∧
    t = f.offset ((publicSetup z y).cost+60+b.cost+e.cost+200)

theorem Online.full (j : Lite.Direct.Workspace (Label d))
    (k : Online c r z y s h short a p m) : ∃ t, FullReport c r z y s h short a p m j t := by
  obtain ⟨x,b,e,v,k,l,rfl⟩ := k
  have u : (visible a).Front h short ((visible a).port h short s) x m :=
    (visible_iff h short a _ _).mpr v
  obtain ⟨f,r₀,_⟩ := (Face.front_report j).mp u
  exact ⟨_,x,b,e,f,r₀,k,l,rfl,rfl⟩

theorem FullReport.online (k : FullReport c r z y s h short a p m j t) :
    Online c r z y s h short a p m := by
  obtain ⟨x,b,e,f,v,k,l,rfl,_⟩ := k
  have u : (visible a).Front h short ((visible a).port h short s) x m := Sessions.Report.session v
  exact ⟨x,b,e,(visible_iff h short a _ _).mp u,k,l,rfl⟩

theorem FullReport.unique (cb : Builds c) (rd : Restores r)
    (k : FullReport c r z y s h short a p m j t)
    (l : FullReport c r z y s h short a p m j u) : t = u := by
  obtain ⟨_,_,_,_,v,i,i',_,rfl⟩ := k
  obtain ⟨_,_,_,_,w,k,k',_,rfl⟩ := l
  cases ((Sessions.Report.session v).unique (Sessions.Report.session w)).1
  cases cb.unique i k
  cases rd.unique i' k'
  rw [Sessions.Report.unique v w]

theorem FullReport.tally (k : FullReport c r z y s h short a p m j t) :
    Tallies (slotRoom h short) t p.cost (2*d.levels*(p.value.request.record.length+1)) := by
  obtain ⟨x,b,e,f,v,_,_,rfl,rfl⟩ := k
  refine (v.tally.offset ((publicSetup z y).cost+60+b.cost+e.cost+200)).move ?_ rfl
  simp only [physicalValue,cpuTime,Nat.add_assoc]

end BandInput.Swift
end
end FastLDMI.Blocking.Tree
