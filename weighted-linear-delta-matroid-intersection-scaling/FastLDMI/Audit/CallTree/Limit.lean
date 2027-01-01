import FastLDMI.Audit.CallTree.Fragments
import FastLDMI.Audit.CallTree.Slots

/-! # An invocation bound computed from actual digit command counts -/

namespace FastLDMI.CallTree
open Envelope Reduction Reduction.Physical Numeric.Entry
noncomputable section
set_option maxHeartbeats 250000
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500

variable {K : Type} [Field K] {n x y : ℕ} {v : Backend n x y K}


def Bottom.slot : Bottom v → ℕ
  | .nested l => l.slot
  | _ => 0

def allowance : Expanded v → ℕ
  | .reduction _ | .scaling _ => 0
  | .first _ d => (commands d.numerical).length
  | .next _ d => 1 + (commands d.numerical).length

theorem slot_count (a : Expanded v) : ((bottoms a).map Bottom.slot).sum = allowance a := by
  cases a with
  | reduction | scaling => rfl
  | first x d =>
    rw [bottoms,List.map_map]
    change slots d.log = _
    rw [Child.slots_eq,Source.release,Nat.zero_add]
    rfl
  | next x d =>
    rw [bottoms,List.map_map]
    change slots d.log = _
    rw [Child.slots_eq,Source.release]
    rfl

theorem slot_total (f : Forest v) :
    ((leaves f).map Bottom.slot).sum = (f.map allowance).sum := by
  induction f with
  | nil => rfl
  | cons a f ih =>
    change (((bottoms a) ++ leaves f).map Bottom.slot).sum =
      allowance a + (f.map allowance).sum
    rw [List.map_append,List.sum_append,slot_count,ih]

namespace Handler

omit [Field K] in
theorem bottom_limited {a : Handler v.storage v.engine} {q : Menu} (u : a.Limited q)
    (e : Bottom v) : (bottom a e).permits q e.slot := by
  cases e with
  | reduction | scaling => exact ⟨trivial,le_rfl⟩
  | nested l => exact limited u l

theorem trace_limited {a : Handler v.storage v.engine} {q : Menu} (u : a.Limited q)
    (f : Forest v) {l} (p : Sequence (pieces a f) l) :
    Within q (f.map allowance).sum l := by
  rw [← slot_total]
  exact Sequence.within (bottom a) Bottom.slot (bottom_limited u) p

end Handler

end
end FastLDMI.CallTree
