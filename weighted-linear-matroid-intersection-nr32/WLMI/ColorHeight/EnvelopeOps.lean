import WLMI.ColorHeight.Envelope
import WLMI.ThreadBits.DelayHistory

/-! # Composition rules for delayed matrix heights and fixed formulas -/
noncomputable section
namespace WLMI.ThreadBits.Digits
open WLMI.PivotBits
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace Cap
variable {m f g h : Sample → ℕ} {a b c d : ℕ}

theorem root (u : Cap f) : Cap fun x => MM.root (f x) :=
  (u.add (const 1)).weaken (fun _ => Nat.add_le_add_right (Nat.sqrt_le_self _) _)

theorem scale (u : Cap f) : Cap fun x => MM.scale (f x) := by
  apply ((const 1).add ((const 1024).mul u)).weaken
  intro x
  by_cases hx : f x = 0
  · simp [hx, MM.scale]
  have hp := MM.scale_hi (Nat.pos_of_ne_zero hx)
  exact (show MM.scale (f x) ≤ MM.scale (f x) ^ 10 from Nat.le_self_pow (by decide) _).trans
    (hp.trans (Nat.le_add_left _ _))

theorem log (u : Cap f) : Cap fun x => LV.logR (f x) :=
  ((const 2).mul u).clog

theorem product (F : MM.Formula a b c d) (u : Cap f) (v : Cap g) :
    Cap fun x => Product.fee x.C F (f x) (g x) := by
  unfold Product.fee
  cap_bound

theorem pivot (u : Cap f) (v : Cap g) :
    Cap fun x => PivotBits.budget x.C.g (f x) (g x) := by
  unfold PivotBits.budget
  cap_bound

theorem inverse (F : MM.Family a a a (a+a+d)) (u : Cap f) (v : Cap g) :
    Cap fun x => Inverse.price x.C F (f x) (g x) := by
  unfold Inverse.price Inverse.cap Inverse.width
  apply product F.rule
  all_goals repeat' (with_reducible (first | cap_atoms | apply pivot | cap_op))

theorem rate (u : Cap f) : Cap fun x => Near.rate x.C.g (f x) := by
  unfold Near.rate
  cap_bound

theorem cells (u : Cap f) (v : Cap g) (w : Cap h) :
    Cap fun x => Pending.cellsFee x.C (f x) (g x) (h x) :=
  v.add (w.mul (rate (pivot u v)))

theorem enlarged (u : Cap f) (v : Cap g) :
    Cap fun x => Pending.enlarged x.C (f x) (g x) := by
  unfold Pending.enlarged
  dsimp only
  repeat' (with_reducible (first | cap_atoms | apply rate | cap_op))

theorem history (F : MM.Shapes) (u : Cap f) (v : Cap g) (w : Cap h) :
    Cap fun x => Pending.historyFee x.C F (f x) (g x) (h x) := by
  let z := enlarged (pivot u v) (cells u v w)
  exact ((z.add (product F.P.rule u.scale z)).add
    (product F.Q.rule u.scale z)).add (product F.B.rule u.scale z)

end Cap

macro "cap_form" : tactic => `(tactic|
  first | apply Cap.root | apply Cap.scale | apply Cap.log | apply Cap.product | apply Cap.pivot |
    apply Cap.inverse | apply Cap.cells | apply Cap.enlarged | apply Cap.history | apply Cap.rate |
    exact rapidLength | exact tiersDigits)

macro "cap_cost" : tactic => `(tactic|
  repeat' (with_reducible (first | cap_atoms | cap_op | cap_form)))

end WLMI.ThreadBits.Digits
