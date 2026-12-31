import NR53.LaunchCost
import NR53.Boundary

/-! Prepare an actual digit from the previous stamp. The working
weights of all private columns are zero. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Phase.Trial
open Finset
variable {F : Type} [Field F] [DecidableEq F]

def unpack (x : Input F) (a : Carry F) : Launch.Task F :=
  (((x.rows+extra a+extra a,x.pairs+extra a),a.2.2.1.2,
    tab 0 (x.pairs+extra a) (fun i => if i < x.pairs then 4*x.2.2 i else 0)),a.2.2.2)

def task (t : Trial F) := unpack t.x t.a

theorem first_amount {p h : ℕ} (w : Fin p → ℤ) (i : Fin (p+h)) :
    markedCost (Extra.pay h w) ∅ i = 4*Extra.pay h w i := by
  simp [markedCost,workCost,mark]

theorem price_gap {p h : ℕ} {u v : Fin p → ℤ} (g : ∀ i, 2*u i ≤ 4*v i)
    (i : Fin (p+h)) :
    Extra.pay h (fun i => 2*u i) i ≤ markedCost (Extra.pay h v) ∅ i := by
  rw [first_amount]
  unfold Extra.pay
  split <;> [apply g; simp]

theorem work (t : Trial F) :
    t.task.1.weight = markedCost (charges t.j t.a) ∅ := by
  funext i
  have b : i.val < t.x.pairs+extra t.a := i.isLt
  change tab 0 (t.x.pairs+extra t.a) (fun i => if i < t.x.pairs then 4*t.x.2.2 i else 0)
    i.val = markedCost (Extra.pay (extra t.a) t.x.weight) ∅ i
  rw [tab_in _ _ b]
  have y := first_amount (h := extra t.a) t.x.weight i
  exact (show (if i.val < t.x.pairs then 4*t.x.2.2 i.val else 0) =
      4*Extra.pay (extra t.a) t.x.weight i by
    unfold Extra.pay; split <;> simp [Input.weight]).trans y.symm

theorem weak (t : Trial F) :
    Weak t.task.1.matrix t.task.1.weight (Launch.start t.task).dual := by
  rw [work]
  apply (Stamp.weak t.valid).mono
  exact price_gap (h := extra t.a) (u := old t.j t.a) (v := t.x.weight)
    (fun i => (next_gap t.j t.a i).1)

theorem starts (t : Trial F) : Launch.Starts t.task (charges t.j t.a) := by
  have p : 0 < t.task.1.rows := (t.pos.trans_le (Nat.le_add_right _ _)).trans_le
    (Nat.le_add_right _ _)
  exact ⟨p,t.work,t.weak,t.start,⟨_,Stamp.complete t.valid⟩⟩

end NR53.Phase.Trial
