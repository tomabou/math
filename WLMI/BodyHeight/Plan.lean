import WLMI.BodyHeight.PlanStep

/-! # Scale search has a level bound independent of recursion depth -/
noncomputable section
namespace WLMI.BodyHeight
open History Twin WeightBits Model Model.Build WLMI.Flag
variable {n u d m t b J : ℕ} {w : Fin n → ℚ} {K : Type} [Field K] [DecidableEq K]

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

theorem search (D : ℕ) (f : Families K m J) (j b : ℕ) (hd : 2 ≤ d)
    (hf : ∀ i (hi : i ≤ m), Tame w u d (tree (f i hi).code.program)) :
    Tame w u d (tree (planCode D f j b).program) := by
  induction j generalizing b with
  | zero => exact (last (K:=K) m D).mono hd
  | succ j ih =>
    rw [unfold_plan]
    by_cases h : b < m
    · rw [dite_eq_left h,erase_cost]
      exact test_fit (planCode D f j (2*b)) (f b h.le) D hd (ih _) (hf _ _)
    · rw [dite_eq_right h,erase_cost]
      exact (last (K:=K) m D).mono hd

end WLMI.BodyHeight
