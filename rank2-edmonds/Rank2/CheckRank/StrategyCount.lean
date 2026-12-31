import Rank2.CheckRank.StrategyPath

/-! Counting the leaf decision calls for a prefix of fixed length.
Each pair of subtrees contributes a **sum** of bounds, since any
solution of each side may be used. -/
set_option autoImplicit false
namespace Rank2.Synth.Strategy

open TreeList

theorem flat_count {α β : Type} (l : List α) (f : α → List β) (e : ℕ)
    (hf : ∀ a, (f a).length = e) : (l.flatMap f).length = l.length * e := by
  induction l with
  | nil => simp
  | cons a l ih => simp [hf,ih,Nat.succ_mul,Nat.add_comm]

theorem masks_count (m : ℕ) : (masks m).length = 2^m := by
  induction m with
  | zero => simp [masks]
  | succ m ih =>
    rw [masks,flat_count _ _ (2^m) (fun b => by simp [ih]),pow_succ,Nat.mul_comm]
    rfl

def labels (j : Job) := (min j.n j.p + 1)*2^j.m

theorem reports_count (j : Job) :
    (reports j.n j.p j.m).length = labels j := by
  rw [reports,flat_count _ _ (2^j.m) (fun r => by simp [masks_count])]
  simp [labels]

theorem op_count (w : ℕ) : (operators w).length ≤ 4 := by
  unfold operators
  exact List.length_filter_le _ _

def factor (D : ℕ) : ℕ := 3 + 2*D + 4*D^2

def budget (j : Job) (w d : ℕ) : ℕ := labels j * factor (d+w)^w

theorem factor_pos (D : ℕ) : 0 < factor D := by unfold factor; omega

theorem factor_mono {D E : ℕ} (h : D ≤ E) : factor D ≤ factor E :=
  Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ h))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))

theorem budget_mono {j : Job} {w k d e : ℕ} (hw : w ≤ k) (hd : d ≤ e) :
    budget j w d ≤ budget j k e := by
  apply Nat.mul_le_mul_left
  refine (Nat.pow_le_pow_left (factor_mono (Nat.add_le_add hd hw)) _).trans ?_
  exact Nat.pow_le_pow_right (factor_pos _) hw

theorem budget_step (j : Job) (w d : ℕ) :
    let u := budget j w (d+1)
    labels j + (2*u + (4*(d*(d*u)) + d*(u+u))) ≤ budget j (w+1) d := by
  let u := budget j w (d+1)
  have hu : labels j ≤ u := by
    have := budget_mono (j:=j) (w:=0) (k:=w) (d:=d+1) (e:=d+1) (by omega) le_rfl
    simpa [u,budget] using this
  calc
    _ ≤ u + (2*u + (4*(d*(d*u)) + d*(u+u))) := Nat.add_le_add_right hu _
    _ = u * factor d := by unfold factor; ring
    _ ≤ u * factor (d + (w+1)) := Nat.mul_le_mul_left _ (factor_mono (by omega))
    _ = budget j (w+1) d := by
      unfold u budget
      rw [show d+1+w = d+(w+1) by omega,pow_succ,Nat.mul_assoc]


end Rank2.Synth.Strategy
