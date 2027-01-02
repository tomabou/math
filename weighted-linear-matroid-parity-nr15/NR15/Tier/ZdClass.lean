import NR15.Tier.ZdSweep
import NR15.Tier.ZcTags
import NR15.Tier.SyCircuit
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ruler
open NR53 NR53.Branched NR53.Branched.Refill
variable {F : Type} [Field F] [DecidableEq F] {X S Y : Type} {ι : Type*}
  {T : ι → ℝ}


abbrev RowData (F : Type) :=
  ((Refill.File F × Fast.Ranges) × ℤ × Mem ℕ) × Fast.Totals × Mem ℕ

theorem paid_masks (a : ι → RowData F) (t : Budget T)
    (u : ∀ i, ((a i).1.1.1.count:ℝ) * ((a i).1.1.2.1.1+1:ℝ) ≤ T i) :
    Paid F a (fun i =>
      masks (a i).1.1.1 (a i).1.1.2 (a i).1.2.1 (a i).1.2.2 (a i).2.1 (a i).2.2) T := by
  let b := fun j : ((RowData F × ℕ) × ℕ) × (ℕ × Bool) =>
    let x := j.1.1.1
    let o := j.1.1.2
    pickStep x.1.1.2 x.2.1 x.2.2 o (Fast.peak x.1.1.1 o) j.1.2 j.2
  let e := fun j : (RowData F × ℕ) × (ℕ × Bool) =>
    let x := j.1.1.1
    let i := Fast.peak x.1.1 j.1.2
    (j.2.2,decide ((j.2.1:ℤ)+x.2.1 < (x.2.2 i:ℤ)))
  let e' := fun j : (RowData F × ℕ) × (ℕ × Bool) =>
    let x := j.1.1.1
    let i := Fast.peak x.1.1 j.1.2
    (j.2.2,decide ((j.2.1:ℤ)+x.2.1+1 ≤ (x.2.2 i:ℤ)))
  have f : Fixed F e := by
    refine Fixed.congr (f:=e') (by unfold e';wireStep) ?_
    intro j
    simp [e,e',Int.add_one_le_iff]
  exact sweep (F:=F) (n:=fun x : RowData F => x.1.1.1.count) (m:=fun x => x.1.1.2.1.1)
    (init:=fun _ => (false,false)) (start:=fun _ => (0,false)) (step:=b) (finish:=e)
    (by wireStep) (by wireStep) (by wireStep) (by wireStep) (by unfold b;wireStep)
    f a t u

end NR15.Ruler
