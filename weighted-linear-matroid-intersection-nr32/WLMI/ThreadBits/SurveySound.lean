import WLMI.ThreadBits.SurveyDot

/-! # Application of syntax certificates to the actual interpreter -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
namespace WLMI.ThreadBits.Scanning
open Twin (tree Instruction Value Link Program)
open WLMI.Model
variable {K X X' Y Y' U U' Z Z' : Type} [Field K] [DecidableEq K] {C : Machine K}
  {n m b k t l j i : ℕ} {a d e : Twin.Tree} {I : Link X X'} {J : Link Y Y'}
  {p : Cmd K X Y} {q : Cmd K X' Y'}


theorem Easy.sound (L : Laws C) (R : RunsPair C) (h : Easy a t) : Rated C a t := by
  induction h with
  | free ha => exact Rated.pure L R ha
  | add => exact Rated.add C
  | sub => exact Rated.sub C
  | test ha hb => exact Testable.zero (Testable.probe L R ha hb)
  | prepared hp ha hb =>
    exact Testable.zero (Testable.seq L R hp (Testable.probe L R ha hb))
  | seq _ _ g h => exact Rated.seq R g h
  | pair _ _ g h => exact Rated.pair g h
  | branch _ _ _ g h i => exact Rated.branch g h i
  | option _ _ _ g h i => exact Rated.option L R g h i
  | sum _ _ _ g h i => exact Rated.sum L R g h i
  | table _ g => exact Rated.table g
  | fold _ _ g h => exact Rated.fold L R g h
  | repeatUntil _ _ g h => exact Rated.repeatUntil L R g h
  | mono _ e h => exact Rated.mono h e

theorem Easy.safe (L : Laws C) (R : RunsPair C) (h : Easy (tree p) t)
    (hp : Program (shadow C) I J p q) {w : K} (hw : w ≠ 0) (hv : C.g.short b w)
    {x : X} (hx : Good C w b (I.repr x)) :
    C.safe (b+t) (tree p) ((convert C I).repr x) :=
  (h.sound L R hp rfl hw hv le_rfl x hx).1

end WLMI.ThreadBits.Scanning
