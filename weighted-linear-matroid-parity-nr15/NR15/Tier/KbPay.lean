import NR15.Tier.KaBack
import NR15.Tier.ZjAct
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


theorem pay_undo (a : ι → Task F) (t : Budget T)
    (u : ∀ i, ((a i).1.1:ℝ) * ((a i).2.1.1 + 1:ℝ) ≤ T i) :
    Paid F a (fun i => undo (a i).1.1 (a i).1.2 (a i).2.1 (a i).2.2) T := by
  let b := fun j : ((Task F × ℕ) × ℕ) × Mem F =>
    let z := j.1.1.1.2.1
    undoOne j.1.1.1.1.2 (z.2 (z.1-(j.1.2+1))) j.2
  exact Ruler.sweep (F:=F) (n:=fun x : Task F => x.1.1) (m:=fun x => x.2.1.1)
    (init:=fun _ _ => 0) (start:=fun p => p.1.2.2 p.2) (step:=b) (finish:=Prod.snd)
    (by wireStep) (by wireStep) (by wireStep) (by wireStep) (by unfold b;wireStep)
    Fixed.right a t u

variable {X : Type} {a : ι → X} {z : ι → Book F} {m : ι → ℕ}
    {mode : ι → Bool} {g : ι → Grid F} {d r' : ι → ℕ}

theorem undo_paid (p : Paid F a m T) (q : Paid F a mode T) (u : Paid F a z T)
    (v : Paid F a g T) (t : Budget T)
    (h : ∀ i, (z i).1 ≤ r' i * d i)
    (b : ∀ i, (m i:ℝ) * (r' i * (d i:ℝ) + 1) ≤ T i) :
    Paid F a (fun i => undo (m i) (mode i) (z i) (g i)) T := by
  refine ((p.pair q).pair (u.pair v)).seq (pay_undo _ t ?_)
  intro i
  apply le_trans _ (b i)
  exact mul_le_mul_of_nonneg_left (add_le_add_left (by exact_mod_cast h i) _) (by positivity)

end NR15.Log
