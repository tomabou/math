import FastLDMI.Audit.Refund.Observe

/-! # The concrete initial calls in Hardware.wake -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund
open LDMI Control FastLDMI.Steps
open MM (Result)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000

variable {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}
    {c : Current X} {u : Registry q} {a : ℕ}
open Finset LDMI Micro Arms.Dag Spool
open Flow Hardware

variable {I K D P Q : Type} [Fintype I] [LinearOrder I] [Field K] [DecidableEq K]
    [Fintype X] {α : Cable I P} {β : Cable I Q} {dev : Chip I K α β}
    {w : Zone I X K} {rq : Room w.plan.slot}

open Station
set_option maxRecDepth 2400
set_option synthInstance.maxSize 2200
set_option linter.unusedSectionVars false

structure Startup (o : Observe q dev) where
  first : Result dev.State
  keys : X → X
  marks : Finset X
  other : ℕ
  handle : o.names first.value = (Registry.create q keys marks).value
  clock : first.cost = other + (Registry.create q keys marks).cost

def sensorStart (w : Zone I X K) (q : Room w.plan.slot) (A : I → I → K)
    (s : Workspace X) : Startup (sensor w q A s) where
  first := Sensor.start q w.H w.plan.base K
  keys := id
  marks := ∅
  other := callWith 3 + localOps 4 0 4 + w.H.card*(readNode 2+fetch1+store1+test1+pass1)
  handle := rfl
  clock := by simp only [Sensor.start];omega

def deskStart (b : Stage w rq) (A : I → I → K) (s : Workspace X)
    (μ : List X) : Startup (desk b A s) where
  first := Station.start (use w 0) rq μ
  keys := (w.plan.baseTable w.T (0 : I → I → K)).key
  marks := w.publicNames
  other := callWith 3 + callWith 3 + localOps 8 0 5 + localOps 6 0 7 +
    w.H.card*(readNode 2+test1+fetch1+store1+pass1)
  handle := rfl
  clock := by simp only [Station.start,Locker.start,use,Zone.publicNames,Zone.T,Zone.H];omega

namespace Startup
omit [Fintype I] [DecidableEq K]

variable {o : Observe q dev}

theorem starts (a : Startup o) (r : Scratch X) :
    let i := initial d a.keys a.marks r
    Tracks i.value (o.names a.first.value) ∧ (o.names a.first.value).credit = 0 ∧
    a.first.cost = a.other + i.events.length := by
  obtain ⟨h,k,t⟩ := initial_ok d a.keys a.marks r
  rw [a.handle,a.clock]
  exact ⟨⟨h,k⟩,(Registry.create_ok q _ _).2.2.1,congrArg (_ + ·) t.symm⟩

/-- Includes the fresh directory and any chain of settled commands, so
no unmeasured initial balance or reset is needed. -/
theorem total (a : Startup o) (r : Scratch X) {f : Batch X}
    {t : dev.State} {n : ℕ} (h : f.Paid (o.names a.first.value) (o.names t) n) :
    let i := initial d a.keys a.marks r
    let z := history q i.value f.calls
    Tracks z.value.1 (o.names t) ∧
    z.value.2 = (bills (o.names a.first.value) f.calls).2.1 ∧
    a.other + f.other + (i.events ++ z.events).length + (losses q 0 f.calls).sum =
      a.first.cost + n ∧
    (a.other + f.other + (i.events ++ z.events).length < a.first.cost + n ↔
      1 < q.interval ∧ q.interval ≤ writes f.calls) := by
  obtain ⟨p,_,e⟩ := a.starts r
  obtain ⟨m,b,j,l⟩ := h.total p
  have g : (initial d a.keys a.marks r).value.edits = 0 := rfl
  simp only [Batch.work,Batch.waste,g,Nat.zero_add] at j l
  dsimp only
  rw [List.length_append]
  exact ⟨m,b,by omega,by omega⟩

end Startup

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund
