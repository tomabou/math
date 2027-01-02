import NR15.Tier.ZfApply
import NR15.Tier.ZdSweep
import NR15.Tier.SyCircuit
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Log
open NR53 NR53.Repair Matrix Finset NR15.Filtered
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k j l b r : ℕ} [NeZero n]
  {i s : Fin n} {v : F} {x : Fin n → F}
  {A B : Matrix (Fin n) (Fin n) F}
  {ι : Type*} {T : ι → ℝ}


def act (m : ℕ) (mode : Bool) (z : Book F) (x : Grid F) :=
  tab (fun _ => 0) m fun i => applyAll mode z (x i)

theorem Valid.act {z : Book F} {m i : ℕ} (h : Valid n z) (x : Grid F)
    (mode : Bool) (d : i < m) :
    Acts mode (product n z) (data n (x i)) (data n (Log.act m mode z x i)) := by
  rw [Log.act,tab_in _ _ d]
  exact applied_all mode _ h

abbrev Task (F : Type) := (ℕ × Bool) × Book F × Grid F

theorem pay_act (a : ι → Task F) (t : Budget T)
    (u : ∀ i, ((a i).1.1:ℝ) * ((a i).2.1.1 + 1:ℝ) ≤ T i) :
    Paid F a (fun i => act (a i).1.1 (a i).1.2 (a i).2.1 (a i).2.2) T := by
  let b := fun j : ((Task F × ℕ) × ℕ) × Mem F =>
    applyOne j.1.1.1.1.2 (j.1.1.1.2.1.2 j.1.2) j.2
  exact Ruler.sweep (F:=F) (n:=fun x : Task F => x.1.1) (m:=fun x => x.2.1.1)
    (init:=fun _ _ => 0) (start:=fun p => p.1.2.2 p.2) (step:=b) (finish:=Prod.snd)
    (by wireStep) (by wireStep) (by wireStep) (by wireStep) (by unfold b;wireStep)
    Fixed.right a t u

end NR15.Log
