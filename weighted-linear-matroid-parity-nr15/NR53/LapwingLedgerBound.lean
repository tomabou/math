import NR53.LapwingLedgerRebuild

/-! Relate each scanned and packed dimension to the script that the restoration proof certifies. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Restore.Pricing
open Branched Branched.Rescan Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
open Ledger.Masks Branched.Rescan.Period Branched.Rescan.Period.Bound
open Postorder.Split Contacts.Remap Hidden
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {u N k n r p h : ℕ} {B : Input F} {s : Script}
  {A : Mat F r p} {w : Fin p → ℤ} {J V : Selection p}
  {S : Selection r} {L : Prices r h} {l : Ordinary.Answer}
  {cap age : ℕ}

theorem lengths (B : Input F) :
    B.tag.1.1.rows = B.result.1.1.rows ∧ B.tag.1.1.width = B.result.1.1.width ∧
    B.tag.1.1.count = B.result.1.1.count ∧ B.tag.2.1.1 = B.2.2.1.cuts.1 :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem invoice (q : Fit B.2.2.1 u N) (a : Scope δ u N)
    (f : Feasible A w L J S) (b : Granted A w L J V S l B cap age)
    (row : 2*r ≤ u^12) (label : B.1.size+B.1.pairs+B.1.rows ≤ 3*N) :
    Input.Invoice (9/4+δ) B (ceiling δ u N) := by
  obtain ⟨g,h,j,k⟩ := lengths B
  refine ⟨q.post a,?_,a.rebuild (g.trans_le ((b.height_bound f).trans row))
    (h.trans_le (b.width.trans q.width)) ((j.trans b.count).trans_le q.count) (k.trans_le q.cuts)⟩
  have d := a.size
  have m : linear B.1 ≤ 4*(N:ℝ) := by
    unfold linear
    exact_mod_cast (show B.1.size+B.1.pairs+B.1.rows+1 ≤ 4*N by omega)
  exact a.approve (m:=4) (m.trans (mul_le_mul_of_nonneg_left a.large (by norm_num)))
    (by norm_num) (by norm_num)

end NR53.Wedge.Spin.Deferred.Ledger.Restore.Pricing
