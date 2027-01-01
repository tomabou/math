import FastLDMI.Audit.CallTree.Fragment
import FastLDMI.Audit.CallTree.Price

/-! # Typed operation handlers and command receipts -/

namespace FastLDMI.CallTree
open Numeric Numeric.Dispatch Numeric.Entry Steps
set_option maxHeartbeats 250000
set_option synthInstance.maxSize 2200
set_option maxRecDepth 3500

variable {K X : Type} [Field K] {m i : ℕ} {C : StorageOps m i K X}
  {E : ChartEngine m i K X} {h : 0 < m}


/-- A syntax-directed handler gives code for each actual physical
operation. No clause can take a duration to be charged for the action. -/
structure Handler (C : StorageOps m i K X) (E : ChartEngine m i K X) where
  mount : ∀ z, Plan (C.mount z)
  forest : ∀ x, Plan (C.forest x)
  read : ∀ x, Plan (C.read x)
  command : ∀ x q, Plan (E.call x q)

namespace Handler

structure Safe (a : Handler C E) : Prop where
  mount : ∀ z, (a.mount z).Stable
  forest : ∀ x, (a.forest x).Stable
  read : ∀ x, (a.read x).Stable
  command : ∀ x q, (a.command x q).Stable

def content (a : Handler C E) : Leaf C E → Fragment
  | .entry (.field e) => .unit (.step e)
  | .entry (.build e) => .unit (.step e)
  | .entry (.forest x u) => .effect (a.forest x) u.result u.ticks u.run
  | .entry (.mount z u) => .effect (a.mount z) u.result u.ticks u.run
  | .engine (.instruction e) => .unit (.step e)
  | .engine (.command c) => .effect (a.command c.source c.request) c.result c.ticks c.run
  | .retrieval x u => .effect (a.read x) u.result u.ticks u.run
  | .finalOp o => .unit (.digit o)
  | .field e => .unit (.step e)

omit [Field K] in
theorem content_cost (a : Handler C E) (l : Leaf C E) : (a.content l).cost = l.ticks := by
  cases l with
  | entry e => cases e <;> rfl
  | engine e =>
    cases e with
    | instruction => rfl
    | command c => exact (Nat.zero_add c.ticks).symm
  | retrieval | finalOp | field => rfl

omit [Field K] in
theorem content_safe {a : Handler C E} (d : a.Safe) (l : Leaf C E) : (a.content l).safe := by
  cases l with
  | entry e =>
    cases e with
    | field | build => exact trivial
    | mount z => exact d.mount z
    | forest x => exact d.forest x
  | engine e =>
    cases e with
    | instruction => exact trivial
    | command c => exact d.command c.source c.request
  | retrieval x => exact d.read x
  | finalOp | field => exact trivial

end Handler

end FastLDMI.CallTree
