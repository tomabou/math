import NR53.ThinShift
import NR53.FirstArea

/-! Read the physical board, preserve the key, compute stable pair addresses and provision the empty stacks together at the digit boundary. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phase.Trial
open Finset Snapshot Ordinary Launch
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ} {k : ℕ}

open Branched

def handover (i : Trial F) := (i.task,Launch.prepare i.task)

theorem paid_surface :
    Paid F handover (fun i : Trial F => fieldAt i.task)
      (fun i => (2:ℝ)*spanSize i.task.1) := by
  let T := fun i : Trial F => (2:ℝ)*spanSize i.task.1
  have v := Paid.input (F:=F) (a:=handover) (T:=T)
  have r (i : Trial F) : (i.task.1.rows:ℝ) ≤ T i := by
    unfold T spanSize; exact_mod_cast (show i.task.1.rows ≤ 2*(i.task.1.rows+2*i.task.1.pairs) by omega)
  have p (i : Trial F) : (i.task.1.pairs:ℝ) ≤ T i := by
    unfold T spanSize; exact_mod_cast (show i.task.1.pairs ≤ 2*(i.task.1.rows+2*i.task.1.pairs) by omega)
  have b : Budget T := fun i => le_trans (by exact_mod_cast i.starts.pos) (r i)
  have y := (v.fst.fst.pair v.snd.fst).seq (paid_pairTips (fun i : Trial F => (Launch.source i.task).1)
    (fun i => i.starts.source_ok.1) b r p)
  have u := v.snd.snd.fst.pair y
  apply u.seq (paid_load _ b _)
  intro i
  change ((askMove i.task).size:ℝ) ≤ (2:ℝ)*spanSize i.task.1
  exact_mod_cast i.slots.2.2.1

end NR53.Phase.Trial
