import NR53.InitLabPeriodPointer
import NR53.TieLabMidRewind

/-! Replaying an exposed layer with both ordinary pairs and protected virtual stars. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical Branched.Rescan.Period
variable {F U H Y : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {E : A.Resolution}
  {q : Fin n → Y} {K D : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} {t : U → F} {i j : Fin n} {k : H}
variable [DecidableEq F] {P₀ : H → FamilyOut F (Fin n)}
  {z z' : Cabinet F} {d P Q : Fin n → ℤ} {u α : ℤ}
  {J G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {color : Fin n → Bool}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {h h' : Fin n → Pile F} {l : Fin n → Fin n} {s p f : Fin n → ℤ}
  {C : Matrix (Fin n) (Fin n) F} {L : Set (Fin n)} {y : Fin n → Fin n → F}
variable {a R T : ℕ} {v v' : Grid F}
variable {c : Fin n → Bool} {β : Fin n → F} {g : Fin n → Fin n} {b : Bool}

def Anchored (root : Fin n → Fin n) (z : Cabinet F) :=
  ∀ i : Fin n, pointed z i.val 0 = (root i).val

def Payments (root : Fin n → Fin n) (p f : Fin n → ℤ) :=
  ∀ i, i ≠ root i → p (root i) + p i = f (root i) + f i

theorem Anchored.hop (w : Look A z P₀) (d : ∀ i, TrueDepth (piles n z i))
    (a : Anchored root z) : Anchored root (hopBack z) :=
  fun i => (hop_pointer w i (d i) (Nat.zero_le _) (Nat.zero_le _)).symm.trans (a i)

open Phys.Recording in
theorem cost_step (w : Look A z P₀) (d : ∀ i, TrueDepth (piles n z i))
    (a : Anchored root z) (i : Fin n) (u : i ≠ root i)
    (v : Uncut J root (piles n z) (Wedge.home A) B.B C M)
    (r : ∀ i, root (root i) = root i) :
    Recording.shift w.guide (root i) (piles n z) (elapsed z) +
      Recording.shift w.guide i (piles n z) (elapsed z) = 0 := by
  have e := v.chart.covers _ _ (r i)
  have f := (home_iff A _ _).mp e
  have q := w.guide.together f
  have p₁ : w.guide.toHead (root i) = w.guide.toHead i := Subtype.ext q
  have b : w.guide.stage.level (root i) = w.guide.stage.level i := by
    rw [← w.guide.stage.common (root i),q,w.guide.stage.common]
  have m : newFrame w.guide (root i) ↔ newFrame w.guide i := by unfold newFrame; rw [b,p₁]
  have l := w.state.saved
  have y : (piles n z (root i)).1 = (piles n z i).1 :=
    ((l _).size _ f).trans ((l _).size _ rfl).symm
  simp only [Recording.shift,y,m]
  split
  next c₁ =>
    have a₁ := a i
    have j₀ : 0 = (z.2 i.val).2.1 := ((d i).head.mp c₁.1).symm
    rw [pointed,savedName,ite_eq_left j₀,w.state.root.data.hub] at a₁
    have c₂ : Wedge.home (startHubs A z.1.1) i = root i := Fin.ext a₁
    rw [steady_at w.guide c₁.2] at c₂
    rw [← mul_add,opposite w.guide q b (.inl (q.trans c₂)) u.symm,mul_zero]
  exact zero_add _

theorem walk_price (w : Walk A z P₀ z')
    (v : Uncut J root (piles n z) (Wedge.home A) B.B C M)
    (d : ∀ i, TrueDepth (piles n z i)) (a : Anchored root z)
    (r : ∀ i, root (root i) = root i) :
    Anchored root z' ∧ Payments root (leafPrice n z') (leafPrice n z) ∧
    ∀ i, |leafPrice n z' i - leafPrice n z i| ≤ (leftTime z:ℤ) := by
  induction w generalizing C M with
  | stop => exact ⟨a,fun _ _ => rfl,fun i => by simp⟩
  | @step U H _ B A z y P₀ w _ ih =>
    obtain ⟨_,u,_⟩ := event w v
    obtain ⟨a',b,t⟩ := ih u (StepView.next_depth w d) (a.hop w d)
    refine ⟨a',?_,?_⟩
    · intro i e
      rw [b i e,StepView.quote w,StepView.quote w,add_add_add_comm,
        cost_step w d a i e v r,add_zero]
    intro i
    have l := abs_sub_le (leafPrice n y i) (leafPrice n (hopBack z) i) (leafPrice n z i)
    have e : |leafPrice n (hopBack z) i - leafPrice n z i| ≤ (elapsed z:ℤ) := by
      rw [StepView.quote w,add_sub_cancel_left]; exact shift_in _ _ _ _
    have m := t i
    have o : leftTime (hopBack z) = leftTime z - elapsed z := rfl
    have k := w.le
    omega

end NR53.Repair.Actual.Middle.Veil
