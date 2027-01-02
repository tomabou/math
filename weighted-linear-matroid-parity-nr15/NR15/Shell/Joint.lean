import NR15.Shell.Surface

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

def price (u : Labeled F) := tapeTime u.1.1 u.2.1 + trimTime u.1.1 u.2.1

theorem bounds (u : Labeled F) : tapeTime u.1.1 u.2.1 ≤ price u ∧
    trimTime u.1.1 u.2.1 ≤ price u ∧ 1 ≤ price u := by
  have m : 1 ≤ trimTime u.1.1 u.2.1 := (Shrink.sizes _).1
  have p := le_add_of_nonneg_left
    (zero_le_one.trans ((grid_pos u.1.1 u.2.1).trans (tape_room _ _).1))
      (a:=trimTime u.1.1 u.2.1)
  exact ⟨le_add_of_nonneg_right (zero_le_one.trans m),p,m.trans p⟩

theorem pay_light (g : ∀ i, Runs.Short.Sound (z i).1.1 (z i).2.1 (z i).2.2) :
    Paid F z (fun i => light (refolded (z i).1 (z i).2.1)) (price ∘ z) := by
  let T := price ∘ z
  let X : ι → Issue F := fun i => ((z i).1.1,(z i).2)
  have l := fun i => bounds (z i)
  have b : Budget T := fun i => (l i).2.2
  have e := Paid.input (F:=F) (a:=z) (T:=T)
  have y : Paid F z X T := e.fst.fst.pair e.snd
  have t := y.seq ((pay_tape X g).mono (fun i => (l i).1))
  have p := ((Fixed.lit (F:=F) 0).empty.empty.empty).paid z b
  have c := y.seq (((trim_pay X).seq (Shrink.pay_table _)).mono (fun i => (l i).2.1))
  have w := (((y.fst.fst.fst.snd.pair (c.pair t)).pair p).pair e.fst.snd.fst.snd.fst).pair e.fst.snd
  let u := fun i => light (packRuns (z i).1 (z i).2.1)
  have f : Fixed F (fun y : Package F => light y) := by unfold light erase; circuit
  exact (w.seq ((paid_mute u).mono (fun i => (mute_room (z i).1 (z i).2.1).trans (l i).2.1))).thenFixed f b


end NR15.Shell
