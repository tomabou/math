import NR15.Flag.PaleBatchPay

/-! The whole pass pays for the old and new packet plus one
dark-core scan per pair. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Pale.Batch
open NR53 NR15.Run Finset NR15.Root.DNS NR15.Root.DNS.RangeCheck Bundle Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {L : Type} [DecidableEq L] {N i j n m a k : ℕ}
    {ι : Type} {T : ι → ℝ}
    {d D : Ledger F N L}


theorem paid {a : ι → Input F}
    (u : Budget T) (h : ∀ i, (tally (a i):ℝ) ≤ T i) :
    Paid F a (run ∘ a) T := by
  let s := bundle ∘ a
  have b : Paid F a s T := Paid.input.pair (paid_list u h)
  have w : ∀ i, (width (s i).1:ℝ) ≤ T i := by
    intro i
    refine le_trans ?_ (h i)
    change (width (a i):ℝ) ≤ _
    exact Nat.cast_le.mpr ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  have t : ∀ i, (Fringe.width (install (s i)):ℝ) ≤ T i := by
    intro i
    refine le_trans ?_ (h i)
    apply Nat.cast_le.mpr
    change width (a i) + Bundle.count (handle (a i)).1 ≤ _
    unfold tally Counter.width
    omega
  have j : Paid F s (install ∘ s) T :=
    (Paid.input.pair (paid_rates u w)).thenFixed
      (show Fixed F (fun v : Summary F × Mem ℤ =>
        (((handle v.1.1).1,base v.1.1,width v.1.1),(seat v.1.1,exitPrice v.1.1),v.2)) by
          circuit) u
  exact b.seq (((j.seq (Fringe.paid u t)).pair (paid_tree u w)).pair (paid_codes u w))

end NR15.Flag.Ordered.Pale.Batch

