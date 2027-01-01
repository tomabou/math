import FastLDMI.Audit.Outside.Drive
import FastLDMI.Audit.Outside.Seal

/-!
# Unconditional, deterministic demand at the selected prefix

The prefix search returns the inbox and position. The second pass
runs on that inbox, without consulting a winning bit. Even the bit it
produces follows from its own single final request.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware.Once.Pull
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
    {storage limit : ℕ} {b b' : Result (List p.port.Table)}

def Execute (A : I → I → K) (μ : List X) (g : Pilot w q hs) (p : Backend I K D)
    (storage limit : ℕ) (xs : List (Bid D I K)) (win : Bool) (z : Artifact D I X K)
    (b : Result (List p.port.Table)) :=
  let v := choosePrefix A μ g p storage limit xs
  let u := v.1
  let x := copyBefore u.value.1.position xs
  let m := warmup A μ g D
  ∃ e, Direct u.value.2 (wheels A g D) m.value x.value win e ∧
    let t := gatherReports A g D e.value
    z = ⟨(u.value.1,t.value),u.cost+x.cost+m.cost+(e.cost+t.cost)+receiptCost⟩ ∧ b = v.2

theorem Execute.unique {y v : Bool}
    (h : Execute A μ g p storage limit xs y z b)
    (e : Execute A μ g p storage limit xs v r b') :
    y = v ∧ z = r ∧ b = b' := by
  obtain ⟨_,d,rfl,rfl⟩ := h
  obtain ⟨_,g,rfl,rfl⟩ := e
  obtain ⟨rfl,rfl⟩ := d.unique g
  exact ⟨rfl,rfl,rfl⟩

theorem demand (h : Once.Session A μ g p storage limit xs z b) :
    Execute A μ g p storage limit xs z.value.1.answer z b := by
  obtain ⟨⟨_,d,rfl⟩,rfl⟩ := h
  exact ⟨_,direct d,rfl,rfl⟩

theorem delivered (h : Hardware.Session A μ g p storage limit xs z b) :
    ∃ r, Execute A μ g p storage limit xs z.value.1.answer r b ∧ r.value = z.value ∧ r.cost ≤ z.cost := by
  obtain ⟨r,e,i,k⟩ := session_ok h
  refine ⟨r,?_,i,k⟩
  rw [← i]
  exact demand e

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware.Once.Pull
