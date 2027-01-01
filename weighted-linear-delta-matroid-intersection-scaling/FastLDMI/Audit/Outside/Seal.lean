import FastLDMI.Audit.Outside.Chips
import FastLDMI.Audit.Outside.Observe
import FastLDMI.Blocking.Pipe.Tier.LiteSession
import FastLDMI.Execution.Closure

/-!
# Closing a trial without re-running warmup or the synchronous devices

The result of the selected prefix gives both the decision and the retained
cache. Its cost is added once. The trial table returned in parallel is
carried unchanged, so the separate numeric-round accounting is preserved.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware.Once
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I K D P Q : Type} [LinearOrder I] [Field K]
    {α : Cable I P} {β : Cable I Q} {u : Chip I K α β}
    {M : Station.Inbox I K}

open Station
variable {X : Type} [LinearOrder X] [Fintype X] [Fintype I] [DecidableEq K]
    {w : Zone I X K} {q : Room w.plan.slot}
    {A : I → I → K} {μ : List X} {hs : List (Finset I)}
    {g : Pilot w q hs} {xs : List (Bid D I K)}
    {p : Backend I K D} {z r : Artifact D I X K}
    {storage limit : ℕ} {b : Result (List p.port.Table)}

def Close (A : I → I → K) (μ : List X) (g : Pilot w q hs) (xs : List (Bid D I K))
    (u : Result (Decision I D × Inbox I K)) (z : Artifact D I X K) :=
  let x := copyBefore u.value.1.position xs
  let m := warmup A μ g D
  ∃ e, Run u.value.2 (wheels A g D) m.value x.value u.value.1.answer e ∧
    let t := gatherReports A g D e.value
    z = ⟨(u.value.1,t.value),u.cost+x.cost+m.cost+(e.cost+t.cost)+receiptCost⟩

theorem Close.unique {u : Result (Decision I D × Inbox I K)}
    (h : Close A μ g xs u z) (v : Close A μ g xs u r) : z = r := by
  obtain ⟨e,c,rfl⟩ := h
  obtain ⟨t,d,rfl⟩ := v
  cases c.unique d
  rfl

theorem finish_ok {u : Result (Decision I D × Inbox I K)}
    (h : Finish A μ g xs u z) :
    ∃ r, Close A μ g xs u r ∧ r.value = z.value ∧ r.cost ≤ z.cost := by
  obtain ⟨_,⟨e,j,rfl⟩,rfl⟩ := h
  obtain ⟨t,a,b,c⟩ := plays (wheels_short A D g) j
  refine ⟨_,⟨_,a,rfl⟩,?_,?_⟩
  · simp only [b,gatherReports_exact,sealResult,gather]
  simp only [b,gatherReports_exact,sealResult,gather]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right c _) _) _

def Session (A : I → I → K) (μ : List X) (g : Pilot w q hs) (p : Backend I K D)
    (storage limit : ℕ) (xs : List (Bid D I K)) (z : Artifact D I X K)
    (b : Result (List p.port.Table)) :=
  let v := choosePrefix A μ g p storage limit xs
  Close A μ g xs v.1 z ∧ b = v.2

theorem session_ok (h : Hardware.Session A μ g p storage limit xs z b) :
    ∃ r, Session A μ g p storage limit xs r b ∧ r.value = z.value ∧ r.cost ≤ z.cost := by
  obtain ⟨t,v,e,c⟩ := finish_ok h.1
  exact ⟨t,⟨v,h.2⟩,e,c⟩

theorem Session.unique {b' : Result (List p.port.Table)}
    (h : Session A μ g p storage limit xs z b)
    (v : Session A μ g p storage limit xs r b') : z = r ∧ b = b' :=
  ⟨h.1.unique v.1,h.2.trans v.2.symm⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware.Once
