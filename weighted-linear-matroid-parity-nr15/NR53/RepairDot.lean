import NR53.RepairNarrow
import NR53.ScanIds

/-! Scalar-cost tabulation of alternating products. The input supplies the dimensions at run time. Each output entry has a separate finite accumulation. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair
open Finset Matrix Front
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n b s j : ℕ} {l : Mem ℕ} {ξ : Mem ℤ}
variable {m q r : X → ℕ} {f : ((X × ℕ) × ℕ) × ℕ → F}

def addF (r : ℕ) (g : ℕ → F) := ∑ i : Fin r, g i.val

theorem addF_scan (r : ℕ) (g : ℕ → F) :
    scan (0:F) (fun i a => a + g i) r = addF r g := by
  rw [addF,Fin.sum_univ_eq_sum_range g]
  induction r with
  | zero => simp [scan]
  | succ i ih => rw [scan,ih,sum_range_succ]

theorem pay_addF {q : X × ℕ → F} (d : Fixed F r) (w : Fixed F q) (a : I → X)
    (h : Budget T) (e : ∀ i, (r (a i):ℝ) ≤ T i) :
    Paid F a (fun i => addF (r (a i)) (fun k => q (a i,k))) T := by
  have u := Fixed.var (F:=F) (X:=(X × ℕ) × F)
  exact (d.payScan (.lit 0) (u.snd.add (u.fst.seq w)) a h e).congr
    (fun i => addF_scan (r (a i)) (fun k => q (a i,k)))

end NR53.Repair
