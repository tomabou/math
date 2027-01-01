import FastLDMI.Blocking.Pipe.Tier.LiteReleaseLine

/-! Open the left pointer only after the first release. The right pointer is forwarded unchanged and is released on the next pulse. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
open Flow
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {A : I → I → K} {d : Arms.Dag.Order X}
    {w : Zone I X K} {rq : Room w.plan.slot} {q : Room d}
    {C E : Finset I} {D : Type}
namespace Hardware

open Station

def hand (b : Stage w rq) (M : Inbox I K) (m : Dispatch X I K) :
    Result (Envelope X I K) :=
  let x := openRow (cacheImage b.area M) m.left m.raw.x
  let z := b.wipe w.H x
  ⟨⟨{m.raw with x := z.value},m.right⟩,localOps 8 0 8+callWith 3+z.cost⟩

def postTwo (b : Stage w rq) :
    Chip I K (arrivedLeft w) (arrival w.matrix X) where
  State := Option (Envelope X I K)
  Note := Unit
  bank _ := 0
  poll _ u := match u with
    | none => ⟨(none,[]),localOps 1 1 1⟩
    | some x => ⟨(some (⟨some x,postB w.plan w.T x.body,false⟩,none),[]),
        invoiceTime+localOps 5 1 10⟩
  take M _ z :=
    let a := hand (readAt b 0) M z
    ⟨(some a.value,[]),a.cost⟩

theorem hand_ok (b : Stage w rq) {m : (Mail X I K)} {M : Inbox I K} {y : Dispatch X I K}
    (v : Loaded b.area w.matrix M C) (h : (arrivedLeft w).rel C m y) :
    DueRight w C (resolve w.H m) (hand (readAt b 0) M y).value ∧
      (hand (readAt b 0) M y).cost = ((release b).read none m).cost := by
  obtain ⟨a,r,rfl,l,k⟩ := h
  have g := b.wipe_ok (U:=w.H) Subset.rfl m.x
  change DueRight w C _ (hand b M _).value ∧ (hand b M _).cost = _
  simp only [hand,Station.cover,reheated b.toLayout v l]
  rw [g]
  exact ⟨⟨k,rfl⟩,rfl⟩

theorem after_hand {m : (Mail X I K)} {z : Envelope X I K}
    (h : DueRight w C m z) (t : C ⊆ E) :
    postB w.plan w.T m = postB w.plan w.T z.body ∧
      Settled w.matrix (expand E (postB w.plan w.T m)) m z := by
  exact ⟨by rw [h.2];rfl,pay_due h.1 t,h.2⟩


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

