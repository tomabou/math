import WLMI.ColorHeight.Miss
import WLMI.NumberHeight.Collect

/-! # The typed costs of every real multiplier used by the search -/
noncomputable section
namespace WLMI.ColorHeight
open NumberHeight WeightBits Design
variable {X : Ty} {a : Expr X .nat} {K : Type} [Field K] [DecidableEq K] {N : ℕ}

theorem tally_value (h : 0 < N) (s : Fin N → K) (w : Design.Name → ℕ)
    (x : X.val K N) (a : Expr X .nat) :
    RealAt 1 N ((tally a).eval h s w x) := by
  let m := a.eval h s w x
  have u : (tally a).eval h s w x = (min N m : ℕ) := by
    change iterate (fun i (y : ℝ) => if decide (m ≤ i) then y else y+1) 0 N = _
    simp only [decide_eq_true_eq]
    simpa only [Nat.cast_zero] using iterate_min m N (fun i => (i:ℝ)) (fun _ y => y+1)
      (by intro i _; simp)
  rw [u]
  exact ⟨min N m,by simp,((min N m : ℕ):ℤ),(min_le_left ..).trans Nat.lt_two_pow_self.le,by simp⟩

theorem Moderate.tally (ha : Controlled a) : Moderate (ColorHeight.tally a) := by
  refine ⟨.tally ha.real,?_,?_⟩
  · apply Controlled.tame
    exact ha.bounded (.atom trivial)
      (.seq (.pair (.seq (.seq (.atom trivial) (.atom trivial)) (.atom trivial))
        (.atom trivial)) (.atom trivial)) (.real _)
  intro K _ _ N h s w x
  exact larger (integral (tally_value h s w x a)) (by unfold budget; omega)

theorem Moderate.miss (ha : Controlled a) : Moderate (missExpr a) := by
  have u := Moderate.tally ha
  refine ⟨.miss ha.real,?_,?_⟩
  · exact (Controlled.mul (Controlled.seq (u.checked.pair (Controlled.atom (o:=.unit) trivial)) (Controlled.atom (o:=.minus) trivial))
      u.inv).tame
  intro K _ _ N h s w x
  exact miss_height (tally_value h s w x a)

end WLMI.ColorHeight
