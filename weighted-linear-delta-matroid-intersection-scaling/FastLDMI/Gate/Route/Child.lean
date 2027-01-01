import FastLDMI.Gate.Route.Digit
import FastLDMI.Audit.CallTree.Invocation

/-! # The storage arguments, initial and final readers, and requests stay fixed -/

namespace FastLDMI.Gate.Route
open CallTree Numeric Numeric.Entry
set_option synthInstance.maxSize 2700
set_option maxRecDepth 3800
set_option maxHeartbeats 270000
set_option linter.unusedSectionVars false

variable {K X : Type} [Field K] {m i : ℕ} {C : StorageOps m i K X}
    {E : ChartEngine m i K X} {k : 0 < m}
    {F : Operation (Fin (Entry.Code.width m i)) (Fin m) X}
    {s : Source m i K X}

namespace Widen
variable (h : Widen E F)

def child (d : Child C E k s) : Child C (swap E F) k s :=
  ⟨d.start,d.last,d.numerical.map h.item,h.digit d.path,d.read⟩

theorem reply (d : Child C E k s) : (h.child d).reply = d.reply := rfl

theorem time (d : Child C E k s) : (h.child d).time = d.time := by
  rw [Child.time_eq,Child.time_eq]
  simp only [child,h.tally_map]

include h in
theorem invoke {y : Reply m i X} {t : ℕ} (d : invocation C E k s y t) :
    invocation C (swap E F) k s y t := by
  obtain ⟨c,rfl,rfl⟩ := invocation_iff.mp d
  exact invocation_iff.mpr ⟨h.child c,h.reply c,h.time c⟩

def leaf : Leaf C E → Leaf C (swap E F)
  | .field e => .field e
  | .entry v => .entry v
  | .engine i => .engine (h.item i)
  | .retrieval x r => .retrieval x r
  | .finalOp o => .finalOp o

theorem leaf_time (e : Leaf C E) : (h.leaf e).ticks = e.ticks := by
  cases e with
  | engine i => cases i <;> rfl
  | _ => rfl

theorem child_log (d : Child C E k s) : (h.child d).log = d.log.map h.leaf := by
  simp only [Child.log,List.map_append,List.map_map,child]
  rfl

end Widen

end FastLDMI.Gate.Route
