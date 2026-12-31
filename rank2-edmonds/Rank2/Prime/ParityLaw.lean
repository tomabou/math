import Rank2.Prime.ParityAnswer
import Rank2.Forest.PrimalEmpty

/-! The integer and Boolean outputs of parity recovery descend under every
field extension. The ground-field point is the indicator of the returned mask. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Parity
open Matrix Finset Pencil Primal

variable {n p m r : ℕ} {K L : Type} [Field K] [Field L]
    {a : Data n n m K} {s : Support m} {x : Fin m → K}
    {y : Primal.Report n n m}

def Completed (a : Data n p m K) (y : Report n p m) : Prop :=
  y.1 = Pencil.rank a (Support.all m) ∧
  ∀ h : p = n, Form (h ▸ a : Data n n m K) → Answer (h ▸ a : Data n n m K) (h ▸ y : Report n n m)

theorem Completed.success {a : Data n n m K} {y : Report n n m} (hc : Completed a y)
    (ha : Form a) : Answer a y := hc.2 rfl ha

theorem Answer.completed (h : Answer a y) : Completed a y :=
  ⟨h.value,by intro e; cases e; exact fun _ => h⟩

theorem completed_extend {a : Data n p m K} {y : Report n p m} (f : K →+* L) :
    Completed (extend f a) y ↔ Completed a y := by
  unfold Completed
  rw [rank_extend]
  refine and_congr_right fun _ => forall_congr' fun e => ?_
  subst p
  exact imp_congr (Form.extend_iff f) (answer_extend f)

def law : ResultLaw where
  recorded := Completed
  realizes := fun a y _ => Completed a y
  record := fun h => h
  descend := fun {_ _ _ _ _ _ _ _ _ f} h => (completed_extend f).mp h
  ascend := fun h f => (completed_extend f).mpr h

theorem empty : law.Empty := by
  intro n p m K _ h a
  have he := empty_realizes false h a
  refine ⟨he.1.1,?_⟩
  intro e ha
  subst p
  refine ⟨he.1.1,?_,Primal.noIndex n,named_empty _,named_empty _,?_⟩
  · simp [count,Pick,emptyReport]
  · simp [emptyReport]

end Rank2.Parity

