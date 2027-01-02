import NR15.Flag.LeafTally
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Glass.Tally
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
    {a b c i j k t m n w d : ℕ}
    {q : Mem ℤ} {x : Mem ℕ} {y : Mem F}
    {ι : Type*} {T U : ι → ℝ}

open NR53.Branched NR53.Branched.Refill NR53.Wedge.Spin.Deferred.Ledger.Masks
open NR53.Postorder.Split NR53.Contacts.Remap NR53.Branched.Restitch
open NR53.Heavy.Group Sheet
variable {z : Fast.Input F} {r : Refill.File F}
local notation "pt" => Postorder.Split.cut


theorem cost (p : Pack F) : rankBill (slides p.program) ≤ p.bill := by
  change ((p.2.1.1:ℝ)+1)*((p.width:ℝ)+2*p.tape.1+2) ≤
    ((p.size:ℝ)+p.2.1.1+2)*Merge.price (p.width+p.tape.1)
  apply mul_le_mul (by linarith [Nat.cast_nonneg (α:=ℝ) p.size]) _ (by positivity) (by positivity)
  unfold Merge.price
  have u : 1 ≤ (logFactor (p.width+p.tape.1):ℝ) := Nat.one_le_cast.mpr (logFactor_pos _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (show (2:ℝ) ≤ (logFactor (p.width+p.tape.1):ℝ)+1 by linarith) (by positivity))
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) p.width]

theorem paid_final (a : ι → Desk F) (h : ∀ i, (a i).pack.Good) :
    Paid F a (fun i => final (a i).file.width (a i).file) (Desk.total ∘ a) := by
  have v : Budget (Desk.total ∘ a) := fun i => (a i).pack.floor
  have c := Paid.input (F:=F) (a:=a) (T:=Desk.total ∘ a)
  have f := c.fst.seq (paid_pack _)
  have b : Fixed F (slides (F:=F)) := by circuit
  let z := fun i => (a i).pack.program
  have e : ∀ i, Correct (slides (z i)) := fun i => valid (z:=z i) (h i)
  have l := paid_end (F:=F) (slides ∘ z) e
  have r := (f.thenFixed b v).seq (l.mono (fun i => cost (a i).pack))
  exact r.congr (fun i => finish (z:=z i) (h i))

end NR15.Flag.Glass.Tally
