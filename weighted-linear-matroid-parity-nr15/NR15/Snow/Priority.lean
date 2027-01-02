import NR15.Snow.Press
import NR53.PageSerialBare
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Snow


open NR53 NR53.Phys NR53.Front NR53.Phys.Roll NR53.Phys.Reader
open NR53.Phys.Reader.Collect.Splitter NR53.Phys.Uncut
open NR15.Frost (Snapshot)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {n k : ℕ}
  {a b : Layer F} {u u' : Cabinet F} {A A' : I → Cabinet F}

open NR53.Repair.Actual.Middle NR53.Branched NR53.Branched.Restart
variable {x : I → Tableau F} {m N H D : I → ℕ} {U : I → ℝ}

open NR53.Postorder.Split.Pages.Compressed NR53.Phys.Reader.Collect.Balance


open NR53.Postorder.Split NR53.Postorder.Split.Pages NR53.Nested
abbrev keys (n : ℕ) (z : Cabinet F) (v : Tableau F) :=
  (Heavy.run (NR53.Repair.Actual.Middle.operand n z v).2.rankInput).2.1

theorem pay_keys (e : ∀ i, Snapshot (A i) (A' i))
    (a : ∀ i, Bar.Grant (m i) (A i) (x i) (N i) (H i) (D i) (U i)) :
    Paid F (fun i => (A' i,x i)) (fun i => keys (m i) (A i) (x i)) U := by
  let B := fun i => NR53.Repair.Actual.Middle.operand (m i) (A i) (x i)
  have g := fun i => Canvas.open_input (a i).read.valid
  have r := fun i => Canvas.grant (g i) (a i).parts
  have v := canvas_layout B (fun _ => []) g D (fun i => Roll.depth (Roll.layer (A i))) r
  have u := v.fst.seq ((paid_final_order (fun i => bareRank (ranks (B i).1 (B i).2))
    (fun i => bare_ranks _ (survey_ranking_valid (g i)))).mono (fun i => (r i).ranks))
  exact (pay_thin e a).snd.seq (u.mono (fun i => (a i).bill))


end NR15.Snow
