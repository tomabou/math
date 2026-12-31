import NR53.StretchAnchor

/-! Observation at the incremented clock agrees with a fresh stamp made from the complete state. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace NR53.Front.Pulse.Journal.Stream
open EchoCheck Wires
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
open Alarm
variable {B : Grid F} {r : Alarm.Record} {z : Cabinet F}

variable {p : Stamp} {i t : ℕ} {m : Reply F} {π : Alarm.Plan}

namespace Represents
variable (g : Represents p z)
include g

theorem masked (h : z.1.1.1.1.1.2 ≤ z.1.1.1.1.1.1) :
    chart (addTime p t) B = chart (before z) B := by
  change chart p B = _
  unfold chart
  rw [g.dims,g.keys]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
  funext j i
  change rectangle z.1.1.1.1.1.2 z.1.1.1.1.1.1 (gate p B) j i =
    rectangle z.1.1.1.1.1.2 z.1.1.1.1.1.1 (gate (before z) B) j i
  by_cases l : j < z.1.1.1.1.1.2
  · by_cases v : i < z.1.1.1.1.1.1
    · rw [rectangle_in _ l v,rectangle_in _ l v,gate,g.marks j (l.trans_le h),g.marks i v]
      rfl
    simp [rectangle,tab,l,v]
  simp [rectangle,tab,l]

theorem scanned (h : z.1.1.1.1.1.2 ≤ z.1.1.1.1.1.1) :
    snapshot (addTime p (elapsed z)) B = snapshot (before z) B := by
  unfold snapshot
  rw [g.masked h,add_origin,g.base]
  refine Prod.ext (Prod.ext rfl ?_) rfl
  change tab 0 p.1.1 _ = tab 0 z.1.1.1.1.1.1 _
  rw [g.dims]
  funext i
  by_cases l : i < z.1.1.1.1.1.1
  · rw [tab_in _ _ l,tab_in _ _ l,g.finish l]
  rw [tab_out _ _ (le_of_not_gt l),tab_out _ _ (le_of_not_gt l)]

theorem observed (v : Between (armed z) B)
    (h : z.1.1.1.1.1.2 ≤ z.1.1.1.1.1.1)
    (q : EchoCheck.closed (climb z) = true) :
    inspect (addTime p (elapsed z)) B r = Look.corrections z r := by
  rw [← inspect_eq v h q]
  unfold inspect
  rw [g.scanned h]
  exact congrArg (fun l => outcome (snapshot (before z) B) l r) g.rates

end Represents

end NR53.Front.Pulse.Journal.Stream
