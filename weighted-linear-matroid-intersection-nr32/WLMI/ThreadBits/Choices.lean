import WLMI.ThreadBits.Divisions

/-! # Every failed or successful fit test in the price planner -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace WLMI.ThreadBits
open History Height Height.Flow LV WLMI.Gauss WLMI.Flag Model
open Twin (Joint tree)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n r l t a b c u J j k g D m i s d e : ℕ}
    {O : Origin K l r} {P : Policy}

namespace Plan

theorem test (L : Laws C) (hd : D ≤ j) {F : Fitter K n b J} (hf : FitsCode C j F)
    {f : Plot n → Target n} (A : Build K f t)
    (ha : ∀ y, C.safe j (tree A.program) y) (x : V) :
    C.safe j (tree (Flag.withFitCode D F A).program) x := by
  apply C.branch
  · exact C.seq (C.pair (L.lower _ D hd (C.free rfl)) (C.free rfl)) (C.free rfl)
  · exact C.free rfl
  · exact C.seq (C.pair (C.free rfl) (C.seq (C.free rfl) (hf _))) (use L hd A ha _)

private theorem erase_cost {X Y : Type} {f g : X → Y} {a b : ℕ} (p : Build K f a)
    (hg : ∀ x, f x = g x) (hb : a ≤ b) :
    tree ((p.equal hg).limit hb).program = tree p.program := rfl

private theorem unfold_plan (D : ℕ) (f : Families K m J) (j b : ℕ) :
    planCode D f (j+1) b =
      if hb : b < m then
        ((withFitCode D (f b hb.le) (planCode D f j (2*b))).equal
          (g:=plan D f (j+1) b) (by intro x; rw [plan,dite_eq_left hb])).limit (by
            rw [Nat.succ_mul (j+1)]
            have := graph_paid m J D
            have := graph_le (J:=J) hb.le
            omega)
      else
        ((lastCode D).equal (g:=plan D f (j+1) b)
          (by intro x; rw [plan,dite_eq_right hb])).limit (by
            have := graph_paid m J D
            rw [Nat.succ_mul (j+1)]
            omega) := by rfl

theorem choose (L : Laws C) (hd : D ≤ j) {F : Families K n J}
    (hf : ∀ b hb, FitsCode C j (F b hb)) (a b : ℕ) :
    ∀ x, C.safe j (tree (Flag.planCode D F a b).program) x := by
  induction a generalizing b with
  | zero => exact stop L hd
  | succ a ih =>
    rw [unfold_plan]
    by_cases h : b < n
    · rw [dite_eq_left h,erase_cost]
      exact test L hd (hf _ h.le) (Flag.planCode D F a (2*b)) (ih _)
    · rw [dite_eq_right h,erase_cost]
      exact stop L hd

theorem plans (L : Laws C) (hd : D ≤ j) {F : Families K n J}
    (hf : ∀ b hb, FitsCode C j (F b hb)) : PlansCode C j F D k :=
  choose L hd hf J (k+1)

end Plan
end WLMI.ThreadBits
