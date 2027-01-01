import FastLDMI.Refund
import FastLDMI.Blocking.Pipe.Tier.LiteSession

/-! # One directory lifetime, from a real startup to its last call -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund.Sessions
open LDMI Finset Control Micro Arms.Dag Spool Flow Hardware
open MM (Result)
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 260000
set_option maxRecDepth 2800
set_option synthInstance.maxSize 2400

variable {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}

structure Lifetime (X : Type) where
  keys : X → X
  marks : Finset X
  calls : Requests X

namespace Lifetime

/-- Fresh scratch is arbitrary, as is the old data in each command's
workspace. Only the command stream is retained by the observer. -/
def events (t : Lifetime X) (q : Room d) (s : Scratch X) :=
  let i := initial d t.keys t.marks s
  i.events ++ (history q i.value t.calls).events

def expired (t : Lifetime X) (q : Room d) :=
  (losses q 0 t.calls).sum

theorem expired_zero (t : Lifetime X) (q : Room d) :
    t.expired q = 0 ↔ q.interval = 1 ∨ writes t.calls < q.interval := by
  simpa only [expired,Nat.zero_add] using (lossless_iff q q.positive t.calls)

variable [Fintype X]

/-- The primitive observations preserve the result of every query as
well as the last live handle. -/
theorem outputs (t : Lifetime X) (q : Room d) (s : Scratch X) :
    let i := initial d t.keys t.marks s
    let b := Registry.create q t.keys t.marks
    let e := history q i.value t.calls
    let v := bills b.value t.calls
    Tracks e.value.1 v.1 ∧ e.value.2 = v.2.1 ∧
    (t.events q s).length + t.expired q + v.1.credit = b.cost + v.2.2.sum ∧
    b.cost + v.2.2.sum ≤ 200*(d.axis.len+1) + t.calls.length*(512*q.term) :=
  fresh_eq q t.keys t.marks s t.calls

end Lifetime

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund.Sessions
