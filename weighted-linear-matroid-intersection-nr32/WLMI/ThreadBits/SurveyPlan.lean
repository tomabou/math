import WLMI.ThreadBits.SurveySample

/-! # All lengths of the sampled precision search -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
namespace WLMI.ThreadBits.Scanning
open History Height LV WLMI.Gauss WLMI.Flag WLMI.Skin Model
open Twin (tree Joint Value)
open PivotBits.TraceCheck (plain cat fork)
variable {K X : Type} [Field K] [DecidableEq K] {C : Machine K}
  {n r l t a b c u J j k g D m i s d e h N L : ℕ}
  {O : Origin K l r} {x y : History.V}

open Survey

private theorem uncast {X Y : Type} {f g : X → Y} {a b : ℕ}
    (h : Build K f a = Build K g b) (p : Build K g b) (he : f = g) (hb : a = b) :
    tree (h.mpr p).program = tree p.program := by
  subst f b
  rfl

theorem compiled (R : Survey.Room n m r k J l)
    (L : Laws C) (S : FitLaws C) (hj : J ≤ i) (hn : n ≤ i) (hf : Fitting.fee i ≤ j)
    (hd : D ≤ j) (a b : ℕ) (hb : k ≤ b) :
    ∀ x, C.safe j (tree (Survey.compiled (K:=K) R D a b hb).program) x := by
  induction a generalizing b with
  | zero =>
    intro x
    unfold Survey.compiled
    dsimp only [Nat.recAux]
    erw [uncast]
    · exact C.seq (C.free rfl) (Plan.stop L hd _)
    · simp only [Survey.forecast]
    · simp only [Survey.price,zero_add,one_mul]
  | succ a ih =>
    intro x
    by_cases h : b < n
    · unfold Survey.compiled
      dsimp only [Nat.recAux]
      erw [uncast]
      · rw [dite_eq_left h]
        erw [uncast]
        swap; simp only [dite_eq_left h]
        swap; rfl
        exact step L hd _ _ (trial R hb h.le L S hj hn hf) (ih (2*b) (by omega)) x
      · simp only [Survey.forecast]
      · simp only [Survey.price,Nat.succ_mul (a+1)]
    · unfold Survey.compiled
      dsimp only [Nat.recAux]
      erw [uncast]
      · rw [dite_eq_right h]
        erw [uncast]
        swap; simp only [dite_eq_right h]
        swap; rfl
        exact C.seq (C.free rfl) (Plan.stop L hd _)
      · simp only [Survey.forecast]
      · simp only [Survey.price,Nat.succ_mul (a+1)]

end WLMI.ThreadBits.Scanning
