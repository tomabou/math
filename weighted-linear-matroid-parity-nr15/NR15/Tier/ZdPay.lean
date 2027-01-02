import NR15.Tier.ZdSweep
import NR15.Tier.ZbCap
import NR15.Tier.SyCircuit
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ruler
open NR53 NR53.Branched NR53.Branched.Refill
variable {F : Type} [Field F] [DecidableEq F] {X S Y : Type} {ι : Type*}
  {T : ι → ℝ}


abbrev Gather := ℕ × Fast.Ranges × Mem Bool

theorem pay_entries (a : ι → Gather) (t : Budget T)
    (u : ∀ i, ((a i).2.1.1.1:ℝ) * ((a i).1+1:ℝ) ≤ T i) :
    Paid F a (fun i => entries (a i).1 (a i).2.1 (a i).2.2) T := by
  let b := fun j : ((Gather × ℕ) × ℕ) × ℕ =>
    if j.1.1.1.2.2 j.1.2 then min j.2 (j.1.1.1.2.1.2.1 j.1.1.2 j.1.2) else j.2
  exact sweep (F:=F) (n:=fun x : Gather => x.2.1.1.1) (m:=Prod.fst)
    (init:=fun _ => 0) (start:=fun z => Postorder.Split.cut z.1.2.1.1 (z.2+1))
    (step:=b) (finish:=Prod.snd) (by wireStep) (by wireStep) (by wireStep)
    (by wireStep) (by unfold b;wireStep) Fixed.right a t u

abbrev Measure := ℕ × Fast.Ranges × Fast.Totals × Mem ℕ

theorem pay_heights (a : ι → Measure) (t : Budget T)
    (u : ∀ i, ((a i).1:ℝ) * ((a i).2.1.1.1+1:ℝ) ≤ T i) :
    Paid F a (fun i => tab 0 (a i).1 (fun j =>
      budget (a i).2.1 (a i).2.2.1 (a i).2.2.2 j (a i).2.1.1.1)) T := by
  let b := fun j : ((Measure × ℕ) × ℕ) × ℕ =>
    let x := j.1.1.1
    let k := j.1.2
    let e := Postorder.Split.cut x.2.1.1 (k+1)
    if x.2.2.2 k < e then j.2
    else j.2 + Fast.amount x.2.2.1 (x.2.1.2.1 k j.1.1.2) e
  exact sweep (F:=F) (n:=fun x : Measure => x.1) (m:=fun x => x.2.1.1.1)
    (init:=fun _ => 0) (start:=fun _ => 0) (step:=b) (finish:=Prod.snd)
    (by wireStep) (by wireStep) (by wireStep) (by wireStep) (by unfold b;wireStep)
    Fixed.right a t u

end NR15.Ruler
