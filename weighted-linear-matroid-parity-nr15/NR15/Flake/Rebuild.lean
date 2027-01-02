import NR15.Flake.Spend
import NR15.Ascent.Action
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flake


open NR53 NR15.Handoff
open NR53.Front (Cabinet)
open NR15.Chain (Answer test start unit size Send Join bottom fixed_unit fixed_test
  fixed_bottom blank pay_send pay_join Query Desk startAt Strip args after mask report dark axes
  fixed_report fixed_dark fixed_axes)
variable {F : Type} [Field F] [DecidableEq F] {δ c₀ c₁ c₂ T : ℝ}
  {x x' : Chain.Task F} {y y' y₁ y₂ : Answer F} {z z' w w' : Cabinet F}

open NR15.Frost (Snapshot Posted)

variable {a a' b b' : Desk F} {k : ℕ} {u : Chain.Strip}

open NR15.Run
open NR15.Ascent (Cursor resume)
def update (δ : ℝ) : Row (Cursor F) (Cursor F) := fun q r t =>
  resume q ∧ r.1 = (q.1.1,q.1.2-1) ∧ Whole δ (q.1.1 (q.1.2-1),q.2) r.2 t

theorem update_on {q r : Cursor F} (h : update δ q r c₀) : resume q = true ∧ 1 ≤ c₀ := by
  obtain ⟨e,_,_,_,_,_,v⟩ := h
  exact ⟨e,v.pos⟩

theorem pay_update (h : 0 < δ) : Bill F (update (F:=F) δ) := by
  apply Bill.uniform
  intro I a b t w
  have v : Budget t := fun i => (update_on (w i)).2
  have e : Fixed F (fun q : Cursor F => (q.1.1,q.1.2-1)) := by circuit
  have r : Fixed F (fun q : Cursor F => (q.1.1 (q.1.2-1),q.2)) := by circuit
  exact ((e.paid a v).pair ((r.paid a v).seq
    ((pay_whole h).paid (fun i => (w i).2.2)))).congr
      (fun i => Prod.ext (w i).2.1.symm rfl)

def rebuild (δ : ℝ) : Row (Cursor F) (Chain.Desk F) := fun q D t =>
  Stopped (update δ) resume (q,q.1.2) ((q.1.1,0),D) t

theorem pay_rebuild (h : 0 < δ) : Bill F (rebuild (F:=F) δ) := by
  have v := (pay_update (F:=F) h).stop (test:=resume) (by unfold resume;circuit) update_on
  apply Bill.uniform
  intro I a b t w
  exact ((Paid.input.pair Paid.input.fst.snd).seq (v.paid (fun i => w i))).snd



end NR15.Flake
