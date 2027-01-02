import NR15.Tier.ShiftTask
import NR15.Digit.Finish

/-! The signed perturbation uses ordinary digit transitions only.
It starts from the packed certificate of the current branch. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Shift.Task
open NR53 NR53.Phase NR15.Digit Finset
variable {F : Type} [Field F] [DecidableEq F] (t : Task F)

theorem frame_zero : t.frame 0 = t.base := by rw [frame,ite_eq_left rfl]

theorem frame_fee (j : ℕ) (i : Fin t.x.pairs) :
    (t.frame (j+1)).weight i = (2:ℤ)^j * t.adjusted i.val := by
  simp only [frame,Input.weight,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel]
  rw [tab_in _ _ i.isLt,Nat.cast_pow,Nat.cast_ofNat]

theorem gap (k : ℕ) (a : Carry F) (start : k = 0 → a = t.initial) (i : Fin t.x.pairs) :
    2*currentCost (t.frame k) a i ≤ 4*(t.frame (k+1)).weight i ∧
      4*(t.frame (k+1)).weight i ≤ 2*currentCost (t.frame k) a i + 12 := by
  cases k with
  | zero =>
    have e : currentCost (t.frame 0) t.initial = fees (scale t.x.rows) t.x.weight := by
      exact t.zero_fee
    rw [start rfl,e,t.frame_fee]
    simp only [fees,scale,factor,adjusted,Input.weight,pow_zero,one_mul]
    push_cast
    split <;> constructor <;> linarith
  | succ j =>
    unfold currentCost markedCost workCost mark
    rw [t.frame_fee,t.frame_fee,pow_succ]
    split <;> constructor <;> linarith

def Good (j : ℕ) (a : Carry F) : Prop :=
  (j = 0 → a = t.initial) ∧ Invariant (t.frame j) a ∧ Recorded (t.frame j) a

def stage (k : ℕ) (a : Carry F) (p : t.Good k a) : Stage F where
  x := t.frame (k+1)
  a := a
  previous := currentCost (t.frame k) a
  pos := t.pos
  stamp := p.2.1
  compact := p.2.2.1
  length := p.2.2.2
  lo := fun i => (t.gap k a p.1 i).1
  hi := fun i => (t.gap k a p.1 i).2

variable {σ : ℝ} (s : Passes F σ)

def carried : (j : ℕ) → {a : Carry F // t.Good j a}
  | 0 => ⟨t.initial,fun _ => rfl,t.start⟩
  | j+1 =>
    let q := carried j
    let u := t.stage j q.val q.property
    ⟨s.next u,fun h => False.elim (Nat.succ_ne_zero _ h),s.valid u⟩

def current (j : ℕ) := (t.carried s j).val
def state (j : ℕ) := (t.frame j,t.current s j)
def result := t.state s t.length

theorem valid : Invariant (t.result s).1 (t.result s).2 ∧
    Recorded (t.result s).1 (t.result s).2 :=
  (t.carried s t.length).property.2

def step (j : Tick (length (F:=F))) : Stage F :=
  j.1.stage j.2.val (j.1.current s j.2.val) (j.1.carried s j.2.val).property

theorem first : t.state s 0 = (t.base,t.initial) := by rw [state,frame_zero,current,carried]

theorem advance (j : Tick (length (F:=F))) :
    j.1.current s (j.2.val+1) = s.next (step s j) := by rw [current,carried];rfl

end NR15.Tier.Shift.Task
