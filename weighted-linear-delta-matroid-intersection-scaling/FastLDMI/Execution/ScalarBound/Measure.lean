import FastLDMI.Execution.ScalarBound.Capacity

/-! # Scanning the signed values, doubling the place, and seeding the digit array -/

namespace FastLDMI.Scaling.ScalarBound
open DigitSteps Driver Driver.Shield

variable {A B C X S : Type} {m n W b : Nat}
set_option maxHeartbeats 210000

open Safe

theorem measure_start (z : Scaled X m) :
    Safe m b (startMeasureCode X m) z :=
  src.r.pair num

theorem compare (hn : 0 < n) {a : Fin m → Int} {k : Nat}
    (h : ∀ i, (a i).natAbs ≤ width n W) (t : k ≤ horizon n W) :
    Safe m (limit n W) (measuringCode m) (a,power k) := by
  have e := power_width hn t
  unfold measuringCode
  refine neg (Safe.all fun i => ?_)
  have := h i
  refine both ((num.sub src.l.r ?_).le (src.l.l.fetch src.r) ?_)
    ((src.l.l.fetch src.r).less src.l.r ?_) <;> simp only [small,binary,id,limit] <;> omega

theorem double (hn : 0 < n) (a : Fin m → Int) {k : Nat} (t : k ≤ horizon n W) :
    Safe m (limit n W) (advanceMeasureCode m) (a,power k) := by
  have := power_width hn t
  unfold advanceMeasureCode
  refine src.l.pair (src.r.add src.r ?_)
  simp only [small,binary,id,limit]
  omega

theorem digits (hn : 0 < n) (x : X) (u : Int) {a : Fin m → Int} {k : Nat}
    (h : ∀ i, (a i).natAbs ≤ width n W) (t : k ≤ horizon n W) :
    Safe m (limit n W) (initialTableCode X m) (((x,u),a),a,power k) := by
  unfold initialTableCode
  exact src.l.l.pair (src.r.r.pair (table fun i =>
    (src.l.l.r.fetch src.r).sign src.l.r.r (positive hn) (h i) (power_width hn t)))

end FastLDMI.Scaling.ScalarBound

