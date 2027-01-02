import NR15.Flag.RefitTags
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Refit
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset NR15.Run NR15.Flag.Glass NR15.Root NR15.Reel NR15.Filtered
open NR53.Branched NR53.Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {κ : Replace.Packet F} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
    {n i j k b t l N H M : ℕ} {d : Fin n → ℕ} {μ : Fin n → Prop}
    {χ : Fin n → Bool} {m r : Mem Bool} {q : Mem ℕ}
    {ι : Type*} {T U : ι → ℝ} {δ : ℝ}


open NR53.Contacts.Remap

abbrev Plot (F : Type) := Replace.Packet F × Fast.Ranges × Mem ℕ

theorem paid_top (a : ι → Plot F) (s : Budget T)
    (h : ∀ i, ((a i).1.1:ℝ)*((a i).2.1.1.1+1:ℕ) ≤ T i) :
    Paid F a (fun i => top (a i).1 (a i).2.1 (a i).2.2) T := by
  let B := fun i => (a i).1.1
  let V := fun i => (((a i).2.1.1.1+1:ℕ):ℝ)
  have u : Budget V := Budget.of_nat fun _ => Nat.succ_pos _
  refine Paid.tabulate (n:=B) s u 1 (by simpa [B,V] using h)
    Paid.input.fst.fst ((Fixed.bit false).paid _ s) ?_
  let d := fun j : Tick B => (a j.1,j.2.val)
  have v := u.pull (fun j : Tick B => j.1)
  let X := Plot F × ℕ
  have z := Fixed.payScan
    (show Fixed F (fun x : X => x.1.2.1.1.1) by circuit)
    (Fixed.num 0)
    (show Fixed F (fun x : (X × ℕ) × ℕ =>
       tallyStep x.1.1.1.2.1 (x.1.1.1.1.2.1.2 x.1.1.2).1 x.1.1.2 x.1.2 x.2) by circuit)
    d v (fun _ => Nat.cast_le.mpr (Nat.le_succ _))
  have g : Fixed F (fun x : X × ℕ =>
      decide (x.1.1.2.2 (x.1.1.1.2.1.2 x.1.2).1 ≤ x.2)) := by circuit
  exact (Paid.input.pair z).thenFixed g v

end NR15.Flag.Refit
