import NR15.Tier.ZfAppend
import NR15.Tier.NaSpread
import NR53.TieLabMidTrialNew
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Reel
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Filtered NR15.Log
open Branched Branched.Refill Postorder Postorder.Split Contacts.Remap
open NR53.Repair.Actual.Middle.Transit
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l b t r a d o j : ℕ} [NeZero n]
  {i : Fin n} {e : Fin m ↪ Fin n} {c : Postorder.Split.Table}
  {κ κ' : Replace.Packet F} {μ : Fin n → Prop}
  {u : Moves F} {z : Log.Book F} {p : Mem ℕ} {x : Grid F}
  {A B G : Matrix (Fin n) (Fin n) F}
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}


theorem full_cat (n : ℕ) [NeZero n] (κ : Replace.Packet F) (b l t : ℕ) :
    full n κ b (l+t) = full n κ b l * full n κ (b+l) t := by
  induction t with
  | zero => simp [full]
  | succ t ih =>
    rw [← Nat.add_assoc]
    unfold full at ih ⊢
    rw [taken (A:=fun _ => True) trivial,taken (A:=fun _ => True) (k:=t) trivial,
      ih,Matrix.mul_assoc,Nat.add_assoc b l t]

theorem full_roll (s : Sane n κ) (g : o+m ≤ κ.1)
    (v : ∀ l < m, Old.pin n κ (o+l) = i) :
    full n κ o m = changeAt i (rolls n κ o m) := by
  induction m with
  | zero => rw [show rolls n κ o 0 = 0 by ext; simp [rolls],change_zero];rfl
  | succ m ih =>
    have d : rolls n κ o (m+1) = rolls n κ o m + Old.delta n κ (o+m) := by
      funext i;rw [rolls,sum_range_succ];rfl
    have y := v _ (Nat.lt_succ_self _)
    have l : o+m < κ.1 := by omega
    have e := ih l.le (fun j t => v _ (Nat.lt_succ_of_lt t))
    unfold full at e ⊢
    rw [taken (A:=fun _ => True) trivial,e,step,y,d]
    rw [← y]
    exact change_comp _ _ (s.zero _ l)

theorem full_cut (r : Ranges n κ c p x) (s : Sane n κ) (h : k < c.1) :
    let u := pushers n c p x
    ∃ i : Fin n, u.2.1 k = i.val ∧ u.2.2 k i.val = 0 ∧
      changeAt i (partCol (u.2.2 k) n) =
        full n κ (cut c k) (cut c (k+1) - cut c k) := by
  let i := Old.pin n κ (Runs.tip c k)
  have t : p k = i.val := (r.center _ h).trans (s.address _ (r.blocks.room h))
  refine ⟨i,(tab_in 0 p h).trans t,?_,?_⟩
  · simp only [pushers,rectangle_in _ h i.isLt,ite_eq_left (decide_eq_true t.symm)]
  have d : partCol (n:=n) ((pushers n c p x).2.2 k) n =
      axisRow n (pushers n c p x).2.2 k := by
    ext q
    simp only [partCol,axisRow,ite_eq_left q.isLt]
  rw [d,r.read s h]
  exact (full_roll (o:=cut c k) (m:=cut c (k+1) - cut c k) (i:=i) s (by rw [Nat.add_sub_of_le (r.blocks.step k h).le];exact r.blocks.upper h)
    (fun _ w => (r.interval s h w).1)).symm

end NR15.Reel
