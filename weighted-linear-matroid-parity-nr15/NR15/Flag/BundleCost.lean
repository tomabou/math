import NR15.Flag.Bundle

/-! Compile a fresh ledger and either replay stage by linear
passes over the actual solver records. -/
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

variable {a : ι → Job F}
  (u : Budget T)
  (h : ∀ i, ((a i).1.1.1.1.1:ℝ) ≤ T i)
  (e : ∀ i, (Wires.len (wires (a i)).1:ℝ) ≤ T i)
  (w : ∀ i, ((Wires.outside (wires (a i))).1:ℝ) ≤ T i)

include u h e
theorem paid_issued : Paid F a (issued ∘ a) T := by
  have z := (show Fixed F (fun y : Job F => sheet y false) by circuit).paid a u
  have y := (show Fixed F (fun y : Job F => Wires.len (wires y).1) by circuit)
  have t : Paid F a (net ∘ a) T :=
    y.payTab (Fixed.int 0) (show Fixed F (fun x : Job F × ℕ =>
      Wires.rates (wires x.1).1 x.2 - x.1.2.2) by circuit) a u e
  exact ((y.paid a u).pair (z.seq (Issue.paid_after u h e))).pair
    (((show Fixed F (fun v : Job F => Wires.palette (wires v).1) by circuit).paid a u).pair
      (t.pair (z.seq (Issue.paid_fresh u e))))

include w
theorem paid_stage (d : Bool) : Paid F a (fun i => stage (a i) d) T := by
  have z := (show Fixed F (fun y : Job F => sheet y d) by
    cases d <;> circuit).paid a u
  exact z.seq (Issue.paid_stage u h e w)

end NR15.Flag.Ordered.Bundle
