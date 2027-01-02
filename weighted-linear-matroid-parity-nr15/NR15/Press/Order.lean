import NR15.Press.Build

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Press

open NR53 NR53.Branched NR53.Branched.Restart NR53.Branched.Refill NR53.Front NR53.Phys
open NR53.Ordinary NR53.Phys.Reader NR53.Postorder.Split NR53.Postorder.Split.Pages
open NR53.Postorder.Split.Pages.Compressed
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k t h n l c m d : ℕ} {δ : ℝ}
  {y : Revision F} {u : Branched.Sheet F} {a : ι → Branched.Sheet F}
variable {H N K D : ι → ℕ}
  {U : List (Fin (operand u).2.width)}

open NR53.Nested Phys.Reader.Collect.Balance
set_option maxHeartbeats 900000 in
theorem priority (g : ∀ i, Grant δ (a i) (H i) (N i) (K i) (D i) (T i)) :
    Paid F (fun i => limited (a i)) (fun i => finalRanks (a i)) T := by
  have e := Paid.input (F:=F) (a:=fun i => limited (a i)) (T:=T)
  have p := (Restart.control_input a (fun i => (g i).old.runs)).mono (fun i => (g i).openTime)
  have y := p.seq (NR15.Press.pay_compile (fun i => sparseInput (a i)) (fun i => (g i).compile))
  choose Z f using fun i => (g i).plan
  let A := fun i => operand (a i)
  have r (i) := Canvas.grant (f i).1 (f i).2.1
  have v := canvas_layout A Z (fun i => (f i).1) D (fun i => ceiling (a i)) r
  have u := v.fst.seq ((paid_final_order (fun i => bareRank (ranks (A i).1 (A i).2))
    (fun i => bare_ranks _ (survey_ranking_valid (f i).1))).mono (fun i => (r i).ranks))
  exact (e.snd.snd.fst.snd.fst.pair y).seq (u.mono (fun i => (f i).2.2))

open NR53.Contacts.Remap NR53.Contacts.Remap.Runs.Short
theorem width {t : ℝ} (q : Grant δ u h n k d t) : ((copy (sent u)).1.width:ℝ) ≤ (t:ℝ) := by
  have e := ((Shell.bounds (component u)).2.1).trans q.write
  have f := Shrink.sizes (trimmed (component u).1.1 (component u).2.1)
  exact (le_add_of_nonneg_right zero_le_one).trans (f.2.2.2.1.trans e)


end NR15.Press
