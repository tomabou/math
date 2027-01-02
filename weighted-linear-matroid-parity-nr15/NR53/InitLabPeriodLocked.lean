import NR53.InitLabPeriodPointer
import NR53.StackWalk

/-! A period carries a bottom index and current pivot for every original axis. Numerical steps leave all saved frames below that position untouched. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D d e u r m N t k a b l : ℕ} {x y : Cabinet F} {h g z : Pile F}
  {i j : Fin n}
variable {U H : Type} [Fintype U] {B : Family F (Fin n) U} {R : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {μ ρ : Fin n → ℕ}

structure Locked (D t : ℕ) (μ ρ : Fin n → ℕ) (x : Cabinet F) : Prop where
  depth : ∀ i : Fin n, TrueDepth (x.2 i.val)
  time : ∀ i : Fin n, WithinTime D t (μ i) (x.2 i.val)
  pin : ∀ i : Fin n, pointed x i.val (μ i) = ρ i

def firstMark (n D : ℕ) (x : Cabinet F) (i : Fin n) := mark D (x.2 i.val)
def firstLabel (n D : ℕ) (x : Cabinet F) (i : Fin n) := pointed x i.val (firstMark n D x i)

theorem first (D : ℕ) (v : ∀ i : Fin n, TrueDepth (x.2 i.val)) :
    Locked D 0 (firstMark n D x) (firstLabel n D x) x :=
  ⟨v,fun i => at_start (v i) D,fun _ => rfl⟩

def Untouched (μ : Fin n → ℕ) (x y : Cabinet F) :=
  ∀ (i : Fin n) (l : ℕ), l < μ i → (x.2 i.val).2.2 l = (y.2 i.val).2.2 l

theorem Untouched.trans {v : Cabinet F} (w : Untouched μ x y) (a : Untouched μ y v) :
    Untouched μ x v := fun i e g => (w i e g).trans (a i e g)

theorem Locked.next (v : Locked D t μ ρ x) (p : 0 < D)
    (w : Look R x P) (u : t + elapsed x < D+2) :
    Locked D (t + elapsed x) μ ρ (hopBack x) ∧ Untouched μ x (hopBack x) := by
  have z (i : Fin n) := hop w i (v.depth i)
  have e (i : Fin n) := (v.time i).advance p u (z i)
  exact ⟨⟨StepView.next_depth w v.depth,e,fun i =>
    (hop_pointer w i (v.depth i) (v.time i).held (e i).held).symm.trans (v.pin i)⟩,
    fun i => (z i).saved (v.time i).held⟩

theorem Locked.walk (v : Locked D t μ ρ x) (p : 0 < D)
    (w : Front.Walk R x P y) (u : t + leftTime x < D+2) :
    Locked D (t + leftTime x) μ ρ y ∧ Untouched μ x y := by
  induction w generalizing t with
  | stop _ e => rw [e,Nat.add_zero];exact ⟨v,fun _ _ _ => rfl⟩
  | @step U H _ B R x y P w _ ih =>
    have g := w.le
    obtain ⟨a,c⟩ := v.next p w (by omega)
    have r := ih a (by rw [Look.spent];omega)
    rw [Look.spent,Nat.add_assoc,Nat.add_sub_of_le w.le] at r
    exact ⟨r.1,c.trans r.2⟩

end NR53.Branched.Rescan.Period
