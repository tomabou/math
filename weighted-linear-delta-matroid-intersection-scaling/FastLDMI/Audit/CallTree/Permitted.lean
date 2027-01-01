import FastLDMI.Audit.CallTree.Cap
import FastLDMI.Audit.CallTree.Handler

/-! # No one-command trace contains multiple service invocations -/

namespace FastLDMI.CallTree
open Numeric Numeric.Dispatch Numeric.Entry Steps
set_option maxHeartbeats 250000
set_option synthInstance.maxSize 2200
set_option maxRecDepth 3500

variable {K X : Type} [Field K] {m i : ℕ} {C : StorageOps m i K X}
  {E : ChartEngine m i K X} {h : 0 < m}


/-- The only leaves which can contain a service are physical commands
and a carry's forest extraction. -/
def Leaf.slot : Leaf C E → ℕ
  | .entry (.forest _ _) => 1
  | .engine (.command _) => 1
  | _ => 0

namespace Handler

structure Limited (a : Handler C E) (q : Menu) : Prop where
  mount : ∀ z, (a.mount z).permits q 0
  read : ∀ x, (a.read x).permits q 0
  forest : ∀ x, (a.forest x).permits q 1
  command : ∀ x r, (a.command x r).permits q 1

omit [Field K] in
theorem limited {a : Handler C E} {q : Menu} (d : a.Limited q) (l : Leaf C E) :
    (a.content l).permits q l.slot := by
  cases l with
  | entry e =>
    cases e with
    | field | build => exact ⟨trivial,le_rfl⟩
    | mount z => exact d.mount z
    | forest x => exact d.forest x
  | engine e =>
    cases e with
    | instruction => exact ⟨trivial,le_rfl⟩
    | command c => exact d.command c.source c.request
  | retrieval x => exact d.read x
  | finalOp | field => exact ⟨trivial,le_rfl⟩

end Handler

end FastLDMI.CallTree
