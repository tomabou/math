import NR15.Press.Order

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

open Nested Restitch Phys.Reader.Collect.Balance
set_option maxHeartbeats 720000 in
theorem serial (p : 0 < δ)
    (g : ∀ i, Grant δ (a i) (H i) (N i) (K i) (D i) (T i)) :
    Paid F (fun i => limited (a i)) (fun i => rank (a i)) T := by
  have b : Budget T := fun i => (g i).compile.one
  have e := Paid.input (F:=F) (a:=fun i => limited (a i)) (T:=T)
  have y := exchange p g
  let z := fun i => ((sent (a i)).1.size,(copy (sent (a i))).1)
  have s : Paid F (fun i => limited (a i)) (fun i => sent (a i)) T :=
    (e.pair y.fst).thenFixed fixed_dispatch b
  have c := s.seq ((pay_copy _).mono (fun i => (g i).crop))
  have w : Paid F (fun i => limited (a i)) z T := s.fst.fst.fst.pair c.fst
  have r := (priority g).congr (fun i => (final_ranks_eq _ (g i).old.sizes).symm)
  refine (w.pair r).seq (pay_cropped z b (fun i => width (g i)) ?_)
  intro i
  apply le_trans _ (g i).crop
  change (((sent (a i)).1.size+1:ℕ):ℝ) ≤ _
  rw [Nat.cast_add,Nat.cast_one,linear]
  gcongr
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)


end NR15.Press
