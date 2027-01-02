import NR15.Shell.Bank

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

def root (u : Labeled F) := reduced (convert (refolded u.1 u.2.1))
def wait (u : Labeled F) := logFactor u.2.1.1

theorem pay_root (g : ∀ i, Runs.Short.Sound (z i).1.1 (z i).2.1 (z i).2.2) :
    Paced F z (fun i => root (z i)) (price ∘ z) (wait ∘ z) := by
  have b : Budget (price ∘ z) := fun i => (bounds (z i)).2.2
  have y := pay_light g
  have f := y.thenFixed fix_boardTail b
  have v := pay_top g
  have m := f.fst.pair (v.fst.pair (f.snd.pair y.snd.snd))
  let Q := wait ∘ z
  have w := Fixed.var (F:=F) (X:=Front.Data F)
  have t := (((m.thenFixed (Fast.Frozen.fixed_thin w) b).pair v.snd).pair y.snd.fst.snd.snd).paced Q
  have u := (y.fst.fst.fst.snd.fst.pair y.snd.fst).paced Q
  have c := Fast.Frozen.thin_towers (fun i => data (z i))
    (fun i => good (Fast.source (y:=(z i).1) (g i)))
  have e := ((pay_cache g).paced Q).seq (c.mono (fun i => timing (z i)))
  exact ((t.pair e).pair u).congr fun i => control _


end NR15.Shell
