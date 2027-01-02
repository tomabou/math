import NR15.Root.LedgerWork

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Ledger
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Hall Vault
variable {X Y F : Type} [Field F] [DecidableEq F]

theorem quick_rays : Quick F (fee (F:=F))
    (fun x => rays x.1.1 x.1.2.1 x.1.2.2 x.2) := by
  have y := (Quick.fixed fee (F:=F) (show Fixed F (fun x : Round F => x.1) by circuit)).after
    quick_panel (fun _ => Nat.mul_le_mul_right _ (Nat.le_succ_of_le (Nat.le_add_right _ _)))
  have l : Quick F fee (fun x : Round F =>
      ((x.1.1,x.1.2.1,panel x.1.1 x.1.2.1 x.1.2.2),x.2)) :=
    ((Quick.fixed _ Fixed.left.fst).pair ((Quick.fixed _ Fixed.left.snd.fst).pair y)).pair
      (Quick.fixed _ Fixed.right)
  have q := l.after quick_pick (fun _ => Nat.mul_le_mul_right _ (Nat.le_succ_of_le (Nat.le_add_left _ _)))
  exact (l.first.pair q).after quick_final (fun x =>
    le_trans (by dsimp only; exact Nat.le_succ_of_le (Nat.le_add_right _ _))
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))

abbrev Space (F : Type) := Entry F × Mem F × ℕ

def answer (s : Stack) (u : Sheet F) (z : Vault.Product F) (d : Mem F) (n : ℕ) :=
  tab (fun _ => 0) n (sense s u z d)

theorem quick_answer :
    Quick F (fun x : Space F => x.2.2*(x.1.1.1+1))
      (fun x => answer x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) := by
  let f (x : Space F × ℕ) (j : ℕ) := -x.1.1.2.2.2.2 j x.2
  exact table (d:=fun x => x.1.1.1)
    (show Fixed F (fun x : Space F => x.2.2) by circuit)
    (show Fixed F (fun _ : Space F => fun _ : ℕ => (0:F)) by circuit)
    (quick_sum (f:=f)
      (show Fixed F (fun x : Space F × ℕ => x.1.1.1) by circuit)
      (show Fixed F (fun x : Space F × ℕ => (x.1.1.2.1.1,x.1.2.1)) by circuit)
      (by unfold f; circuit))
    (fun _ => le_rfl)

def answerAt (x : Round F × ℕ) :=
  answer x.1.1.1 x.1.1.2.1 x.1.1.2.2
    (rays x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.1.2) x.2

def time (x : Round F × ℕ) := fee x.1 + x.2*(x.1.1.1.1+1)

theorem quick_answerAt : Quick F time (answerAt (F:=F)) := by
  have h := (Quick.fixed time (show Fixed F (fun x : Round F × ℕ => x.1) by circuit)).after
    quick_rays (fun _ => Nat.le_add_right ..)
  have u := (Quick.fixed time (F:=F) (show Fixed F (fun x : Round F × ℕ => x.1.1) by circuit)).pair
    (h.pair (Quick.fixed _ Fixed.right))
  exact u.after quick_answer (fun _ => Nat.le_add_left ..)

end NR15.Root.Ledger
