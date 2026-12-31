import NR53.CountSource
import NR53.HeightReindex

/-! All writes while reconstructing the towers store at most one self-pivot
per archive line. The bound does not depend on any dummy indices. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
open Finset Front Phys Refill
open Phys.Reader.Collect
variable {F : Type} [Field F] [DecidableEq F] {i j q : ℕ}

theorem loaded_le (x : Refill.File F) (i q : ℕ) :
    Pile.leads (x.cell i q).2.2 i (x.cell i q).1 ≤
      ∑ o ∈ range q, if (x.flags o).1 = i then 1 else (0:ℕ) := by
  induction q with
  | zero =>
    rw [Pile.no_lead (by rfl),range_zero,sum_empty]
  | succ q ih =>
    rw [sum_range_succ]
    change Pile.leads (x.write i q (x.cell i q)).2.2 i (x.write i q (x.cell i q)).1 ≤ _
    cases h : (x.flags q).2.2.2.2 i
    · simpa only [File.write,h,Bool.false_eq_true,ite_false] using
        ih.trans (Nat.le_add_right _ (if (x.flags q).1 = i then 1 else 0))
    · simp only [File.write,h,ite_true,Pile.leads_add]
      exact Nat.add_le_add_right ih _

theorem loaded_total (x : Refill.File F) (q : ℕ) :
    ∑ i : Fin x.width, Pile.leads (x.cell i.val q).2.2 i.val (x.cell i.val q).1 ≤ q := by
  refine le_trans (sum_le_sum (fun i _ => loaded_le x i.val q)) ?_
  rw [sum_comm]
  have l (o : ℕ) (_ : o ∈ range q) :
      (∑ i : Fin x.width, if (x.flags o).1 = i.val then 1 else (0:ℕ)) ≤ 1 := by
    by_cases a : (x.flags o).1 < x.width
    · let j : Fin x.width := ⟨_,a⟩
      change (∑ i : Fin x.width, if j.val = i.val then 1 else (0:ℕ)) ≤ 1
      simp only [Fin.val_inj,sum_ite_eq,mem_univ,ite_true,le_refl]
    · rw [sum_eq_zero (fun i _ => ite_eq_right (show (x.flags o).1 ≠ i.val by omega))]
      omega
  simpa using sum_le_sum l

theorem count_refresh (y : Package F) : branches (convert y).1 ≤ y.1.count := by
  refine le_trans (le_of_eq ?_) (loaded_total y.1 y.1.count)
  change (∑ i : Fin y.1.width, Pile.leads (y.1.towers i.val) i.val (y.1.heads i.val)) = _
  refine sum_congr rfl (fun i _ => ?_)
  simp only [File.towers,File.heads,File.line,tab_in _ _ i.isLt]

end NR53.Branched.Restart
