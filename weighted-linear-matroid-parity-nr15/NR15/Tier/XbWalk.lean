import NR15.Tier.XbStream
import NR15.Tier.XaRecode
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

theorem paths_step (r : Frame d P α K x A z t D) (h : Separated d P K)
    (m : Timed d P α x) (w : Look A z P₀) (i : Fin n)
    (v : ∀ j, TrueDepth (piles n z j)) :
    Paths n z (hopBack z) i (max 0 (t+elapsed z-d i) - max 0 (t-d i)) :=
  Paths.along (both w v).1 (both w v).2 (traced_step r h m w i (v i))

theorem paths_walk (j : Walk A z P₀ z') (r : Frame d P α K x A z t D)
    (h : Separated d P K) (m : Timed d P α x) (i : Fin n)
    (v : ∀ a, TrueDepth (piles n z a)) :
    Paths n z z' i
      (max 0 (t+leftTime z-d i) - max 0 (t-d i)) := by
  induction j generalizing t D with
  | stop _ e =>
    rw [e,Nat.cast_zero,add_zero,sub_self]; exact Paths.refl _ _ _
  | @step U H _ B A z y P₀ w _ ih =>
    have a := (paths_step r h m w i v).trans (ih (r.step h m w) (StepView.next_depth w v))
    have u : t+(elapsed z:ℤ)+leftTime (hopBack z) = t+leftTime z := by
      rw [Look.spent];have := w.le;omega
    rw [u] at a
    convert a using 1
    omega

theorem paths_sailed (v : Launch s P d K f D A z P₀)
    (h : Joined s P d times color f K) (j : Walk A z P₀ z') (i : Fin n)
    (e : ∀ a, TrueDepth (piles n z a)) :
    Paths n z z' i ((leftTime z:ℤ)-d i) := by
  have q := paths_walk j v.frame h.separated h.initial i e
  have := v.limit i
  have := h.nonneg i
  convert q using 1
  omega




theorem paths_recode (r : ∀ j, Trace n z z' j 0)
    (e : ∀ j : Fin n, depthOf z j = depthOf z' j)
    (p : ∀ j : Fin n, pinOf z j = pinOf z' j)
    (s : ∀ j : Fin n, Watch.Save (piles n z j) (piles n z' j) (depthOf z j)) :
    Paths n z z' i 0 := by
  have u (j : Fin n) (k) (y : k ≤ depthOf z j) : pointed z j.val k = pointed z' j.val k := by
    change (if k = depthOf z j then pinOf z j else _) = (if k = depthOf z' j then pinOf z' j else _)
    rw [← e,← p]
    split
    · rfl
    next b => exact congrArg (fun (c : ℕ × ℕ × F) => c.2.1) ((s j).cores k (by omega))
  have a : Flow z z' n := ⟨fun j => by rw [e];omega, fun j _ b _ => u j _ b,
    fun i j _ => ⟨by rw [e,e,add_comm],fun _ => by have := e i;omega,fun _ => by have := e i;omega⟩⟩
  have b : Flow z' z n := ⟨fun j => by rw [e];omega, fun j _ _ b => (u j _ b).symm,
    fun i j _ => ⟨by rw [e,e,add_comm],fun _ => by have := e i;omega,fun _ => by have := e i;omega⟩⟩
  exact Paths.along a b (r i)

theorem paths_thin (z : Cabinet F) (i : Fin n) : Paths n (Uncut.thin z) z i 0 :=
  paths_recode (fun j => traced_thin (piles n z j) (pinOf z j))
    (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨le_rfl,fun _ _ => rfl⟩)

end NR15.Watch
