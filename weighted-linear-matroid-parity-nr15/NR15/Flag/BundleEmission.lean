import NR15.Flag.BundleBlock

/-! Simultaneous compilation of the two replay plans, the retained roster
and the new immutable support records. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bundle
open NR53 NR15.Run NR15.Root.Flag Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {L : Type} [DecidableEq L] {N i j k n m : ℕ}
    {ι : Type} {T : ι → ℝ}
    {d : Ledger F N L}


variable {a : ι → Input F} {U : ι → ℝ}
  (u : Budget T) (v : Budget U)
  (h : ∀ i, ((a i).1.1.1.1.1.1:ℝ) ≤ T i)
  (e : ∀ i, (Wires.len (wires (a i).1).1:ℝ) * U i ≤ T i)
  (w : ∀ i, ((Wires.outside (wires (a i).1)).1:ℝ) ≤ T i)
  (t : ∀ i, ∀ j < Wires.len (wires (a i).1).1, ((Wires.arms (wires (a i).1) j).1:ℝ) ≤ U i)

include u v h e w t
theorem paid_emit : Paid F a (emit ∘ a) T := by
  let b := fun i => (a i).1
  have g : ∀ i, (Wires.len (wires (b i)).1:ℝ) ≤ T i :=
    fun i => (le_mul_of_one_le_right (by positivity) (v i)).trans (e i)
  have z : Paid F a b T := Fixed.var.fst.paid a u
  have k : Paid F a (batch ∘ a) T := (show Fixed F (@batch F) by circuit).paid a u
  exact (z.seq (paid_issued u h g)).pair (((z.seq (paid_stage u h g w false)).pair
    (z.seq (paid_stage u h g w true))).pair (k.seq (TagTree.paid_add u v e t)))

end NR15.Flag.Ordered.Bundle

