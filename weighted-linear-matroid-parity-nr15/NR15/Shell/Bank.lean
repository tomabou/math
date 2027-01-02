import NR15.Shell.Joint

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shell

open NR53 NR53.Branched NR53.Branched.Restart NR53.Branched.Refill NR53.Front NR53.Phys
open NR53.Phys.Uncut NR53.Postorder.Split
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {x : Refill.File F} {y : Package F} {v : Fast.Ranges}
  {i j k t h n l c m d : ℕ} {δ : ℝ}
open NR53.Contacts.Remap NR53.Contacts.Remap.Runs.Short
variable {z : ι → Labeled F}

def pack (u : Labeled F) := light (refolded u.1 u.2.1)
def data (u : Labeled F) : Fast.Input F :=
  ((pack u).1, Fast.spans u.1.1 u.2.1 u.2.2)
def cache (u : Labeled F) := Fast.cache (data u).1 (data u).2

theorem timing (u : Labeled F) : Fast.timing (data u) ≤ price u :=
  (Fast.time_le u).trans ((tape_room _ _).2.1.trans (bounds u).1)

theorem pay_cache (g : ∀ i, Runs.Short.Sound (z i).1.1 (z i).2.1 (z i).2.2) :
    Paid F z (fun i => cache (z i)) (price ∘ z) := by
  let X : ι → Issue F := fun i => ((z i).1.1,(z i).2)
  have p := Paid.input (F:=F) (a:=z) (T:=price ∘ z)
  have e := (p.fst.fst.pair p.snd).seq ((Fast.paid_spans X).mono (fun i => (bounds (z i)).1))
  exact ((pay_light g).fst.pair e).seq
    ((Fast.paid_cache (fun i => data (z i))).mono (fun i => timing (z i)))

theorem pay_top (g : ∀ i, Runs.Short.Sound (z i).1.1 (z i).2.1 (z i).2.2) :
    Paid F z (fun i => ((pack (z i)).1.heads,(pack (z i)).1.fees)) (price ∘ z) := by
  have b : Budget (price ∘ z) := fun i => (bounds (z i)).2.2
  let y := fun i => cache (z i)
  have t : ∀ i, ((y i).1.1.1.width:ℝ) ≤ price (z i) := fun i =>
    (le_add_of_nonneg_right zero_le_one).trans ((Fast.time_room (data (z i))).2.1.trans (timing (z i)))
  refine ((pay_cache g).seq (Fast.paid_headers y b t)).congr ?_
  intro i
  have a := good (Fast.source (y:=(z i).1) (g i))
  exact Prod.ext a.heads_eq a.fees_eq


end NR15.Shell
