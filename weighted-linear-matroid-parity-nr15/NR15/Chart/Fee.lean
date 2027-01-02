import NR15.Chart.Locate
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
def renew (y : Branched.Sheet F) (D : Marks F) :=
  update y.2.1.1.1 y.1.1.1.1.1.1 y.2.1.2.1 y.2.1.2.2.1.1 (initialArchive y.1) y.2.2.2 D

open Phys Front Restart
variable [DecidableEq F] {ι : Type*} {W : ι → ℝ}

abbrev Feed (F : Type) := ℕ × Addr × Mem Bool × MixTable F × Marks F

def cellAt (x : Feed F × ℕ) : Cell F :=
  adjustCell x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2

set_option maxHeartbeats 1000000 in
theorem fixed_cellAt : Fixed F (cellAt (F:=F)) := by circuit

theorem paid_adjusted (a : ι → Feed F)
    (o : Budget W) (k : ∀ i, ((a i).1:ℝ) ≤ W i) :
    Paid F a (fun i => adjusted (a i).1 (a i).2.1 (a i).2.2.1
       (a i).2.2.2.1 (a i).2.2.2.2) W := by
  have t : Fixed F (fun _ : Feed F => ((0,0,0,0) : Cell F)) := by circuit
  exact Fixed.payTab Fixed.var.fst t fixed_cellAt a o k

theorem paid_renew (a : ι → Sheet F) (D : ι → Marks F)
    (g : ∀ i, runsReady (a i).1)
    (o : ∀ i, openTime (a i) ≤ W i)
    (p : ∀ i, ((a i).2.1.1.1:ℝ) ≤ W i) :
    Paid F (fun i => (limited (a i),D i)) (fun i => renew (a i) (D i)) W := by
  let N := fun i => (a i).1.1.1.1.1.1
  let Q := fun i => Reduce.pack (N i) (initialArchive (a i).1)
  let P := fun i => (a i).2.2.2
  have b := fun i => open_bounds (a i)
  have u : Budget W := fun i => (b i).1.trans (o i)
  have y := Paid.input (F:=F) (a:=fun i => (limited (a i),D i)) (T:=W)
  have r := y.fst.fst.seq ((control_compacted (fun i => (a i).1) g).mono
    (fun i => (b i).2.1.trans (o i)))
  have d := y.fst.fst.fst.fst.fst.fst.fst
  have s := Reduce.Peel.paid_projection N Q P u
    (fun i => (Nat.cast_le.mpr (ticket_pack _)).trans ((b i).2.2.1.trans (o i)))
  have k := (d.pair (r.pair y.fst.snd.snd.snd)).seq s
  have z := y.fst.snd.fst
  have feed := z.fst.fst.pair (z.snd.fst.pair (z.snd.snd.fst.fst.pair (k.snd.fst.pair y.snd)))
  exact feed.seq (paid_adjusted _ u p)

end NR15.Chart
