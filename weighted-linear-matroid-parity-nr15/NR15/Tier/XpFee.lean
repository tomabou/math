import NR15.Tier.XaWalk
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Watch
open NR53 NR53.Repair NR53.Phys Finset Front Wedge Skew Skew.Hubs
open NR53.Branched.Rescan.Period
variable {F U H : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {P₀ : H → FamilyOut F (Fin n)}
  {d P Q : Fin n → ℤ} {t u α a b : ℤ} {K M D : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} [DecidableEq F] {z z' : Cabinet F}
variable {V : Type} [Fintype V] {s i j : Fin n} {color : Fin n → Bool}
  {times : V → ℤ} {f : V → Fin n → F}
  {h g v : Pile F} {k l r : ℕ}


theorem fee_walk (j : Walk A z P₀ z') (r : Frame d P α K x A z t D)
    (h : Separated d P K) (m : Timed d P α x) (i : Fin n)
    (v : ∀ a, TrueDepth (piles n z a))
    (e : max 0 (t+leftTime z-d i) - max 0 (t-d i) < Repair.length (piles n z' i)) :
    leafPrice n z' i = leafPrice n z i := by
  induction j generalizing t D with
  | stop => rfl
  | @step U H _ B A z y P₀ w j ih =>
    have p := r.step h m w
    have g := StepView.next_depth w v
    have u : t+(elapsed z:ℤ)+leftTime (hopBack z) = t+leftTime z := by
      rw [Look.spent];have := w.le;omega
    have c := (traced_step r h m w i (v i)).cost
    have b := (traced_walk j p h m i g).cost
    have f : (piles n z i).1 ≠ 0 := by
      intro h
      have q : Repair.length (piles n z i) = 0 := by
        simp [Repair.length,h,(v i).head.mp h]
      omega
    rw [ih p g (by omega),StepView.quote w,Recording.shift,
      ite_eq_right (fun e => f e.1),add_zero]

theorem fee_sailed (v : Launch s P d K f D A z P₀)
    (h : Joined s P d times color f K) (j : Walk A z P₀ z') (i : Fin n)
    (e : ∀ a, TrueDepth (piles n z a))
    (u : (leftTime z:ℤ)-d i < Repair.length (piles n z' i)) :
    leafPrice n z' i = leafPrice n z i := by
  apply fee_walk j v.frame h.separated h.initial i e
  have := v.limit i
  have := h.nonneg i
  omega

end NR15.Watch
