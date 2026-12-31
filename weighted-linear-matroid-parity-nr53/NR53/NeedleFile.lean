import NR53.NeedleStock
import NR53.StackRunSource

/-! The actual reload inserts at most one nonzero frame per interval per axis, even when an interval contains many writes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Refill.Fast
open Finset Front Phys Postorder.Split Contacts.Remap
variable {F : Type} [Field F] [DecidableEq F] {i j k a b m n o t h r : ℕ}
  {x : File F} {d : Table} {ι : Type*} {T : ι → ℝ}

open Restart
variable {y : Copy F} {p : Mem ℕ}

variable {v : Ranges}
open Front.Pile

theorem Good.ink_segment (g : Good x v) (e : i < x.width) (q : k < v.1.1)
    (l : cut v.1 k ≤ o) (u : o ≤ cut v.1 (k+1)) :
    inked (x.cell i o).2.2 ≤ inked (x.cell i (cut v.1 k)).2.2 +
      (if v.2.2 k i < o then 1 else 0) := by
  induction o,l using Nat.le_induction with
  | base => exact Nat.le_add_right _ _
  | succ o l ih =>
    have z := ih (Nat.le_of_succ_le u)
    have r : inked (x.cell i o).2.2 ≤ inked (x.cell i (cut v.1 k)).2.2 +
        (if v.2.2 k i < o+1 then 1 else 0) := by
      refine z.trans (Nat.add_le_add_left ?_ _)
      split_ifs <;> omega
    rw [show x.cell i (o+1) = x.write i o (x.cell i o) from rfl]
    simp only [File.write]
    split
    · rw [inked_push]
      change inked (x.cell i o).2.2 + ink (delta x o i) ≤ _
      by_cases f : delta x o i ≠ 0
      · have w := g.hit k q o l u i e f
        rw [w,ite_eq_right (Nat.lt_irrefl _),add_zero] at z
        rw [w,ite_eq_left (Nat.lt_succ_self _),ink,ite_eq_left f]
        exact Nat.add_le_add_right z _
      simp only [ink,ite_eq_right f,add_zero]
      exact r
    exact r

theorem Good.ink_cut (g : Good x v) (e : i < x.width) (q : k ≤ v.1.1) :
    inked (x.cell i (cut v.1 k)).2.2 ≤ k := by
  induction k with
  | zero => rw [g.partition.zero];exact (inked_le _).trans le_rfl
  | succ k ih =>
    refine (g.ink_segment e q (g.partition.step _ q).le le_rfl).trans ?_
    exact Nat.add_le_add (ih (Nat.le_of_succ_le q)) (by split <;> omega)

theorem Good.ink_towers (g : Good x v) (i : ℕ) :
    inked (x.towers i) ≤ v.1.1 := by
  by_cases e : i < x.width
  · rw [File.towers,tab_in _ _ e]
    simp only [File.line,tab_in _ _ e]
    simpa only [g.partition.last] using g.ink_cut e (le_refl v.1.1)
  simp only [File.towers,tab,ite_eq_right e]
  exact (inked_le _).trans (Nat.zero_le _)

theorem ink_resume {y : Sheet F} (g : usable y) (h : PressOK y) (i : ℕ) :
    inked ((rejoin (along y)).1.towers i) ≤ 6*y.1.1.1.1.1.2+2 :=
  ((from_sheet g).ink_towers i).trans h.clipped.2

end NR53.Branched.Refill.Fast
