import FastLDMI.Execution.Frame.Plan

/-! # Lifting action frames to every call of every digit -/

namespace FastLDMI.CallTree
open Global Numeric.Machine
noncomputable section
set_option maxHeartbeats 260000
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500

namespace Handler
open Numeric.Entry

structure Funded {m i : ℕ} {K X : Type} {C : StorageOps m i K X} {E : ChartEngine m i K X}
    (a : Handler C E) : Prop where
  mount : ∀ z, (a.mount z).funded
  read : ∀ x, (a.read x).funded
  forest : ∀ x, (a.forest x).funded
  command : ∀ x r, (a.command x r).funded

variable {K : Type} [Field K] {n x y : ℕ} {v : Envelope.Backend n x y K}

omit [Field K] in
theorem funded {a : Handler v.storage v.engine} (d : a.Funded) (e : Bottom v) :
    (bottom a e).funded := by
  cases e with
  | reduction | scaling => exact ⟨rfl,Nat.one_pos⟩
  | nested l =>
    cases l with
    | entry e =>
      cases e with
      | field | build => exact ⟨rfl,Nat.one_pos⟩
      | mount z => exact d.mount z
      | forest x => exact d.forest x
    | engine e =>
      cases e with
      | instruction => exact ⟨rfl,Nat.one_pos⟩
      | command c => exact d.command c.source c.request
    | retrieval x => exact d.read x
    | finalOp | field => exact ⟨rfl,Nat.one_pos⟩

theorem frame {a : Handler v.storage v.engine} (d : a.Funded)
    (f : Forest v) {l} (p : Sequence (pieces a f) l) : Framed l := by
  apply Sequence.frame _ p
  intro e s
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp s
  exact funded d e

end Handler

end
end FastLDMI.CallTree

