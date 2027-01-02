import NR53.LedgerCore
import NR53.ThinPaid

/-! The initial ledger and the live dictionary are paid for from the same raw trial. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phase.Trial
open Finset Snapshot Ordinary Launch
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ} {k : ℕ}

open Branched
open Packing

theorem paid_register :
    Paid F handover (fun i : Trial F => (fieldAt i.task,prepareLedger i.task.1.pairs (fieldAt i.task)))
      (fun i => (2:ℝ)*spanSize i.task.1) := by
  let T := fun i : Trial F => (2:ℝ)*spanSize i.task.1
  have v := Paid.input (F:=F) (a:=handover) (T:=T)
  have r (i : Trial F) : (i.task.1.rows:ℝ) ≤ T i := by
    unfold T spanSize; exact_mod_cast (show i.task.1.rows ≤ 2*(i.task.1.rows+2*i.task.1.pairs) by omega)
  have p (i : Trial F) : (i.task.1.pairs:ℝ) ≤ T i := by
    unfold T spanSize; exact_mod_cast (show i.task.1.pairs ≤ 2*(i.task.1.rows+2*i.task.1.pairs) by omega)
  have b : Budget T := fun i => le_trans (by exact_mod_cast i.starts.pos) (r i)
  have l (i : Trial F) : ((fieldAt i.task).1.1.1.1.1.1:ℝ) ≤ T i := by
    change ((askMove i.task).size:ℝ) ≤ (2:ℝ)*spanSize i.task.1
    exact_mod_cast i.slots.2.2.1
  have y := paid_surface (F:=F)
  have j := (y.fst.fst.fst.fst.fst.fst.pair v.fst.fst.fst.snd).pair
    (y.snd.snd.snd.fst.pair y.snd.snd.fst)
  exact y.pair (j.seq (IndexStack.paid_seed _ b l p))

end NR53.Phase.Trial
