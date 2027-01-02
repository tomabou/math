import NR15.Tier.GdBooks
import NR15.Tier.SyCircuit
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Forest.Review
open NR53 NR15 NR15.Ruler Finset Branched Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {solver : Sparse.Input F → Sparse.Stage F}
set_option maxHeartbeats 800000

theorem pay_raised (x : ι → Sparse.Input F) (t : Budget T)
    (b : ∀ i, charge (x i).file (x i).spans ≤ T i) :
    Paid F x (fun i => raised (x i)) T := by
  refine Fixed.payTab (show Fixed F (fun u : Sparse.Input F => u.file.width) by wireStep)
    (.bit false) (show Fixed F (fun j : Sparse.Input F × ℕ =>
      decide (j.1.file.table.2 j.2 ≠ j.1.2.2 j.2)) by wireStep) _ t ?_
  intro i
  exact (le_mul_of_one_le_right (by positivity) (show (1:ℝ) ≤ ((x i).spans.1.1:ℝ)+1 by simp)).trans (room (b i)).levels

theorem pay_receipt (x : ι → Sparse.Input F) (y : ι → Sparse.Stage F) (q : ι → ℕ)
    (t : Budget T) (b : ∀ i, charge (x i).file (x i).spans ≤ T i)
    (e : ∀ i, charge (y i).1.1.1 (y i).1.1.2 ≤ T i)
    (h : ∀ i, (x i).file.rows ≤ (x i).file.width)
    (k : ∀ i, (x i).file.width = (y i).1.1.1.width) :
    Paid F (fun i => (x i,y i,q i)) (fun i => receipt (x i) (y i) (q i)) T := by
  let a := fun i => (x i,y i,q i)
  have z : Paid F a a T := Paid.input
  have p := z.fst.fst.fst.fst
  have v := z.fst.fst.fst.snd
  have g := z.snd.fst.fst.fst.fst
  have w := z.snd.fst.fst.fst.snd
  have c := z.fst.seq (pay_raised x t b)
  have s := z.snd.snd.seq ((show Fixed F (fun u : ℕ => 8*(u:ℤ)) from (Fixed.var.scale (.int 8)).congr (fun u => mul_comm ..)).paid _ t)
  have l := p.seq ((show Fixed F (fun u : Refill.File F => u.width) by wireStep).paid _ t)
  have r := p.seq ((show Fixed F (fun u : Refill.File F => u.rows) by wireStep).paid _ t)
  have d := (render_paid p g v w c s l t b e (fun _ => le_rfl) (fun i => (k i).le)).snd
  have f := (render_paid p g v w c s r t b e h (fun i => (h i).trans (k i).le)).snd
  exact (d.fst.pair f.fst).pair (d.snd.pair f.snd)

end NR53.Repair.Actual.Forest.Review
