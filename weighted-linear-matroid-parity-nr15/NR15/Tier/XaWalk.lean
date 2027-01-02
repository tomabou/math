import NR15.Tier.XaTrace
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


def Trace (n : ℕ) (z y : Cabinet F) (i : Fin n) (a : ℤ) :=
  Retained (piles n z i) (piles n y i) (z.1.1.1.1.2.1 i.val) (y.1.1.1.1.2.1 i.val) a

theorem Trace.trans {y : Cabinet F} (h : Trace n z z' i a) (r : Trace n z' y i b) :
    Trace n z y i (a+b) := Retained.trans h r

theorem traced_step (r : Frame d P α K x A z t D) (h : Separated d P K)
    (m : Timed d P α x) (w : Look A z P₀) (i : Fin n)
    (v : TrueDepth (piles n z i)) :
    Trace n z (hopBack z) i
      (max 0 (t+elapsed z-d i) - max 0 (t-d i)) := by
  refine Retained.advance (hop w i v) (by omega) ?_ (fun _ => hop_pointer w i v)
  have a := r.step_spent h m w i
  unfold Spent at a
  unfold piles at a ⊢
  have := abs_nonneg (leafPrice n (hopBack z) i - leafPrice n z i)
  omega

theorem traced_walk (j : Walk A z P₀ z') (r : Frame d P α K x A z t D)
    (h : Separated d P K) (m : Timed d P α x) (i : Fin n)
    (v : ∀ a, TrueDepth (piles n z a)) :
    Trace n z z' i
      (max 0 (t+leftTime z-d i) - max 0 (t-d i)) := by
  induction j generalizing t D with
  | stop _ e =>
    rw [e,Nat.cast_zero,add_zero,sub_self]; exact Retained.refl _ _
  | @step U H _ B A z y P₀ w _ ih =>
    have a := (traced_step r h m w i (v i)).trans (ih (r.step h m w) (StepView.next_depth w v))
    have u : t+(elapsed z:ℤ)+leftTime (hopBack z) = t+leftTime z := by
      rw [Look.spent];have := w.le;omega
    rw [u] at a
    convert a using 1
    omega

theorem traced_sailed (v : Launch s P d K f D A z P₀)
    (h : Joined s P d times color f K) (j : Walk A z P₀ z') (i : Fin n)
    (e : ∀ a, TrueDepth (piles n z a)) :
    Trace n z z' i ((leftTime z:ℤ)-d i) := by
  have q := traced_walk j v.frame h.separated h.initial i e
  have := v.limit i
  have := h.nonneg i
  convert q using 1
  omega

end NR15.Watch

