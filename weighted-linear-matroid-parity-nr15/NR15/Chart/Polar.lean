import NR15.Chart.Fee
import NR53.SparsePressControl
import NR15.Run.Compile

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chart
open NR53 Matrix Finset Skew NR53.Branched
open scoped Classical symmDiff
variable {F : Type} [Field F] {r p h n m : ℕ} {A : Mat F r p}
  {J K V : Selection p} {S T : Selection r}
  {a : Layout p S n} {b : Layout p T m}
  {B C : Matrix (Fin n) (Fin n) F} {D : Matrix (Fin m) (Fin m) F}

open Phys Front Restart
variable [DecidableEq F] {ι : Type*} {W : ι → ℝ}

def polar (x : MixTable F) : MixTable F :=
  fun i => let y := x i
           if y.1 = i then (i,y.2.1 + y.2.2,0) else y

def poleAt (x : Feed F × ℕ) : Cell F :=
  adjustCell x.1.2.1 x.1.2.2.1 (polar x.1.2.2.2.1) x.1.2.2.2.2 x.2

set_option maxHeartbeats 2000000 in
theorem fixed_poleAt : Fixed F (poleAt (F:=F)) := by circuit

theorem paid_polar (a : ι → Feed F)
    (o : Budget W) (k : ∀ i, ((a i).1:ℝ) ≤ W i) :
    Paid F a (fun i => adjusted (a i).1 (a i).2.1 (a i).2.2.1
       (polar (a i).2.2.2.1) (a i).2.2.2.2) W := by
  have t : Fixed F (fun _ : Feed F => ((0,0,0,0) : Cell F)) := by circuit
  exact Fixed.payTab Fixed.var.fst t fixed_poleAt a o k

end NR15.Chart
