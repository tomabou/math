import NR15.Root.HighLadder
import NR15.Run.Compile
import NR53.Magnitude

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Tree
open NR53.Forest NR53.Phase
variable {F : Type} [Field F] [DecidableEq F]
  {I : Type*} {m n : I → ℕ} {t : I → TreeData} {T : I → ℝ}

theorem paid_paths (q : Square n T) (a : ∀ i, m i < n i)
    (b : ∀ i, (t i).1+1 < n i) (y : ∀ i, (n i:ℝ)*n i*logFactor (m i) ≤ T i) :
    Paid F (fun i => (m i,t i)) (fun i => paths (m i) (t i)) T := by
  have h := q.budget
  have v := (paid_info (F:=F) q a b).fst.pair (paid_tree (F:=F) q a b).snd.fst
  refine v.seq ?_
  let B := fun i => load (m i) (t i)
  let U := fun i => (n i:ℝ)*logFactor (m i)
  have g := Budget.of_nat q.pos
  have e : Budget (fun i => (logFactor (m i):ℝ)) := Budget.of_nat (fun _ => logFactor_pos _)
  have r : Budget U := g.mul e
  have w (i) : (m i:ℝ)*U i ≤ (↑(1:ℕ):ℝ)*T i := by
    rw [Nat.cast_one,one_mul]
    apply le_trans _ (y i)
    unfold U; rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (a i).le) (g.nonneg i)) (e.nonneg i)
  have f : Fixed F (fun _ : Bundle => (fun _ : ℕ => ((0,0):ℕ×ℕ))) := by circuit
  apply Paid.tabulate (n:=m) (f:=fun i j => ladder (B i) j (logFactor (m i)+1))
    h r 1 w Paid.input.fst.fst (f.paid B h)
  let A := fun j : Tick m => (B j.1,j.2.val)
  let D := fun j : Tick m => logFactor (m j.1)+1
  let S := fun j : Tick m => ladder (B j.1) j.2.val
  have H := r.pull (fun j : Tick m => j.1)
  have G := g.pull (fun j : Tick m => j.1)
  have lg := (Fixed.var.fst.fst.fst.asInt (F:=F)).paid A H
  have z := (lg.seq (paid_log F (fun j : Tick m => m j.1) H
    (fun j => le_mul_of_one_le_left (e.nonneg _) (g _)))).thenFixed
    (Fixed.var.inc (.num 1)) H
  have c (i) : Forest.count (t i) + 1 ≤ n i :=
    (Nat.succ_le_succ (count_le _)).trans (b i).le
  apply Paid.loop (s:=S) (n:=D) H G 2 _ z
  · have p : Fixed F (fun y : Bundle × ℕ => y.1.1.2.2.1 + 1) := by circuit
    have j : Fixed F (fun y : (Bundle × ℕ) × ℕ => stride y.1.1 y.1.2 y.2) := by circuit
    exact p.payTab ((Fixed.num 0).pair (.num 0)) j A H
      (fun i => (Nat.cast_le.mpr (c i.1)).trans (le_mul_of_one_le_right (g.nonneg _) (e _)))
  · have p : Fixed F (fun y : ((Bundle × ℕ) × ℕ) × Jumps => y.1.1.1.1.2.2.1 + 1) := by circuit
    have j : Fixed F (fun y : (((Bundle × ℕ) × ℕ) × Jumps) × ℕ => skip y.1.2 y.2) := by circuit
    exact p.payTab ((Fixed.num 0).pair (.num 0)) j
      (fun i : Tick D => ((A i.1,i.2.val),S i.1 i.2.val)) (fun i => G i.1)
      (fun i => Nat.cast_le.mpr (c i.1.1))
  intro j
  have l : D j ≤ 2*logFactor (m j.1) := by unfold D; have := logFactor_pos (m j.1); omega
  unfold U
  rw [mul_comm (n j.1:ℝ),←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast l) (g.nonneg _)

end Tree
end NR15.Root.High
