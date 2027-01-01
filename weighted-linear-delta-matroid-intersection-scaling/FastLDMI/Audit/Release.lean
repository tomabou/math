import FastLDMI.Blocking.Pipe.Tier.LiteReleaseRead
import FastLDMI.Execution.Steps.Events

/-! The 28 local steps of the left handoff include both optional-pointer tests and
the outer option, pair and empty record list. The row edit has its own bill. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware.Release
open Station FastLDMI.Steps
noncomputable section

variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [Fintype I]
    {w : Zone I X K} {q : Room w.plan.slot}

def resolve (s : Domain I) (M : Inbox I K) (m : Dispatch X I K) : Evaluation (I → K) :=
  match m.left with
  | none => ⟨m.raw.x,[.load,.branch,.load,.load]⟩
  | some i =>
    match M i with
    | none => ⟨0,[.load,.branch,.load,.fetch,.branch,.literal]⟩
    | some r => ⟨Row.read s r,[.load,.branch,.load,.fetch,.branch,.load]⟩

omit [LinearOrder X] in
theorem resolve_ok (s : Domain I) (M : Inbox I K) (m : Dispatch X I K) :
    (resolve s M m).value = openRow (cacheImage s M) m.left m.raw.x ∧
      (resolve s M m).events.length ≤ 6 := by
  cases k : m.left with
  | none => simp [resolve,k,openRow]
  | some i =>
    cases h : M i <;> simp [resolve,k,openRow,cacheImage,h]

def close : List Event :=
  [.load,.load,.load,.load,.load,.load,
   .allocate,.store,.store,.store,.store,.store,.allocate,.store,.store,
   .allocate,.store,.literal,.allocate,.store,.store,.jump]

variable [DecidableEq K]

def relay (b : Stage w q) (M : Inbox I K) (m : Dispatch X I K) :
    MM.Result (Option (Envelope X I K) × List Unit) :=
  let x := resolve b.area M m
  let z := b.wipe w.H x.value
  let e : Envelope X I K := ⟨{m.raw with x := z.value},m.right⟩
  ⟨(some e,[]),x.events.length + Control.callWith 3 + z.cost + close.length⟩

theorem relay_ok (b : Stage w q) (M : Inbox I K) (m : Dispatch X I K)
    (st : (postTwo b).State) :
    (relay b M m).value = ((postTwo b).take M st m).value ∧
    (relay b M m).cost ≤ ((postTwo b).take M st m).cost := by
  change _ = (some (hand b M m).value,[]) ∧ _ ≤ (hand b M m).cost
  obtain ⟨v,c⟩ := resolve_ok b.area M m
  simp only [relay,hand,v]
  change True ∧ _ + _ + _ + 22 ≤ 28 + _ + _
  exact ⟨trivial,by omega⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware.Release
