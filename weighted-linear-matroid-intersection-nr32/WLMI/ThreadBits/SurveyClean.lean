import WLMI.ThreadBits.SurveyFold
import WLMI.ThreadBits.SurveyRepeat
import WLMI.ThreadBits.SurveyChoice
import WLMI.ThreadBits.SurveyAtom

/-! # Every syntactically clean subroutine preserves all scalar leaves -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
namespace WLMI.ThreadBits.Scanning
open Twin (tree Instruction Value Link Program)
open WLMI.Model
variable {K X X' Y Y' U U' Z Z' : Type} [Field K] [DecidableEq K] {C : Machine K}
  {n m b k t l j i : ℕ} {a d e : Twin.Tree} {I : Link X X'} {J : Link Y Y'}
  {p : Cmd K X Y} {q : Cmd K X' Y'}


theorem clean.linear (h : clean a) : PivotBits.TraceCheck.plain a := by
  induction a <;> simp only [clean,PivotBits.TraceCheck.plain,Bool.and_eq_true] at *
  case atom o => cases o <;> first | rfl | cases h
  all_goals tauto

private theorem unwind_height {w : K} {W : Link U U'} {f : U → List U → Y → Y × ℕ}
    (step : ∀ u us y, Good C w k (W.repr u) → Good C w k ((Twin.stack W).repr us) →
        Good C w k (J.repr y) → Good C w k (J.repr (f u us y).1))
    (ys : List U) (y : Y) (hs : Good C w k ((Twin.stack W).repr ys)) (hy : Good C w k (J.repr y)) :
    Good C w k (J.repr (unwindRun f ys y).1) := by
  induction ys generalizing y with
  | nil => simpa [unwindRun]
  | cons u us ih =>
    have ha := good_stack.mp hs
    have hb : Good C w k ((Twin.stack W).repr us) :=
      good_stack.mpr (fun z e => ha z (List.mem_cons_of_mem _ e))
    rw [unwindRun]
    exact ih _ hb (step u us y (ha _ List.mem_cons_self) hb hy)

private theorem stream_height {w : K} {W : Link U U'} {f : Y → (U × Y) × ℕ}
    (step : ∀ y, Good C w k (J.repr y) → Good C w k ((Twin.pair W J).repr (f y).1))
    (y : Y) (hy : Good C w k (J.repr y)) :
    ∀ i : Fin n, Good C w k (W.repr ((streamRun f n y).1 i)) := by
  induction n generalizing y with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    have ha := step y hy
    intro i
    rw [streamRun]
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using ha.first
    · simpa only [Fin.cons_succ] using ih _ ha.second j

theorem Rated.pure (L : Laws C) (R : RunsPair C) (ha : clean a) : Rated C a 0 := by
  induction a with
  | atom _ => exact Rated.basic ha
  | seq _ _ u v =>
    rw [clean,Bool.and_eq_true] at ha
    exact Rated.seq R (u ha.1) (v ha.2)
  | pair _ _ u v =>
    rw [clean,Bool.and_eq_true] at ha
    exact Rated.pair (u ha.1) (v ha.2)
  | table _ _ u => exact Rated.table (u ha)
  | branch _ _ _ u v g =>
    simp only [clean,Bool.and_eq_true] at ha
    exact Rated.branch (u ha.1.1) (v ha.1.2) (g ha.2)
  | option _ _ _ u v g =>
    simp only [clean,Bool.and_eq_true] at ha
    exact Rated.option L R (u ha.1.1) (v ha.1.2) (g ha.2)
  | sum _ _ _ u v g =>
    simp only [clean,Bool.and_eq_true] at ha
    exact Rated.sum L R (u ha.1.1) (v ha.1.2) (g ha.2)
  | fold n _ _ u v =>
    rw [clean,Bool.and_eq_true] at ha
    exact Rated.mono (Rated.fold (n:=n) L R (u ha.1) (v ha.2)) (by simp)
  | repeatUntil n _ _ u v =>
    rw [clean,Bool.and_eq_true] at ha
    exact Rated.mono (Rated.repeatUntil (n:=n) L R (u ha.1) (v ha.2)) (by simp)

  | alarm s _ u =>
    intro X X' Y Y' I J p q hp he k b w hw hv hk x hx
    refine ⟨C.free (he.symm ▸ clean.linear ha),?_⟩
    cases hp <;> simp only [Twin.tree,Twin.Tree.alarm.injEq,reduceCtorEq] at he
    case alarm hp =>
      have hh := (u ha hp he.2 hw hv hk x hx).2
      rw [Cmd.run]
      split <;> first | exact good_some.mpr hh | exact good_empty
  | stream s _ _ u v =>
    intro X X' Y Y' I J p q hp he k b w hw hv hk x hx
    refine ⟨C.free (he.symm ▸ clean.linear ha),?_⟩
    rw [clean,Bool.and_eq_true] at ha
    cases hp <;> simp only [Twin.tree,Twin.Tree.stream.injEq,reduceCtorEq] at he
    case stream hp hq =>
      have hh := (u ha.1 hp he.2.1 hw hv hk x hx).2
      rw [Cmd.run]
      apply good_array.mpr
      exact stream_height (fun y hy => (v ha.2 hq he.2.2 hw hv hk (x,y) (hx.pair hy)).2) _ hh
  | unwind _ _ _ u v g =>
    intro X X' Y Y' I J p q hp he k b w hw hv hk x hx
    refine ⟨C.free (he.symm ▸ clean.linear ha),?_⟩
    simp only [clean,Bool.and_eq_true] at ha
    cases hp <;> simp only [Twin.tree,Twin.Tree.unwind.injEq,reduceCtorEq] at he
    case unwind hp hq ht =>
      have hh := (u ha.1.1 hp he.1 hw hv hk x hx).2
      have hy := (v ha.1.2 hq he.2.1 hw hv hk x hx).2
      rw [Cmd.run]
      exact unwind_height (fun e es z h hz h' => (g ha.2 ht he.2.2 hw hv hk
        (x,e,es,z) (hx.pair (h.pair (hz.pair h')))).2) _ _ hh hy

end WLMI.ThreadBits.Scanning
