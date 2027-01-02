import NR15.Flag.PaletteIndex

/-! Constructing the physical map costs linear time. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Palette
open NR53 NR15.Run Finset NR15.Root.DNS Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {ι : Type*} {T : ι → ℝ} {X : Type}
  {x y : Ids} {S V : Finset ℕ} {a b : Mem Bool} {p q : ℕ}



variable {r : ι → Sample}
    (t : Budget T) (l : ∀ i, ((r i).1.1.1:ℝ) ≤ T i)
    (n : ∀ i, (Bundle.count (r i).2:ℝ) ≤ T i)
include t l n

theorem paid_input : Paid F r (input ∘ r) T := by
  have v := Fixed.var (F:=F) (X:=Sample)
  have c : Fixed F (fun v : Sample => Bundle.count v.2) := v.snd.fst.fst
  have a : Paid F r (fun i => series (Bundle.count (r i).2)) T :=
    (c.paid r t).pair (c.payTab (Fixed.num 0) Fixed.var.snd r t n)
  have b : Paid F r (fun i => aside (r i).1.1 (r i).1.2.1) T :=
    Stack.paid_take r v.fst.fst
      (show Fixed F (fun z : Sample × ℕ => decide (z.2 ≠ z.1.1.2.1)) by circuit) t l
  have u : Paid F r (fun i => flagged (r i).1.1 (r i).1.2.2) T :=
    Stack.pay_spread (show Fixed F (fun z : Sample × ℕ => decide (z.2 < z.1.1.2.2)) by circuit)
      v.fst.fst (Fixed.bit false).empty t l
  exact (a.pair b).pair ((v.snd.snd.fst.paid r t).pair u)

theorem paid_remap : Paid F r (remap ∘ r) T :=
  (paid_input t l n).seq (paid_merge t n fun i =>
    (Nat.cast_le.mpr (Stack.take_len ..)).trans (l i))

end NR15.Flag.Ordered.Palette
