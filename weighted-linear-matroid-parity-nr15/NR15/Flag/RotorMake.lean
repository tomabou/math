import NR15.Flag.RotorFee

/-! Compile an invocation of the dynamic transfer in linear time
apart from the solver's own circuit length. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Rotor
open NR53 NR15.Run NR15.Root.Flag Numerical Finset
open NR15.Flag.Ordered Bundle Script
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {n m i j l k h a b w u v r t o : ℕ} {e : Bool} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}
    {U V : Bundle.Packet}


variable {A : ι → Input F} (b₀ : Budget T)
    (rows : ∀ i, ((A i).1.1.1.1.1.1:ℝ) ≤ T i)
    (span : ∀ i, (Wires.len (Bundle.wires (A i).1).1:ℝ) ≤ T i)
    (plain : ∀ i, ((Wires.plain (Bundle.wires (A i).1)).1.1:ℝ) ≤ T i)
    (outer : ∀ i, ((Wires.outside (Bundle.wires (A i).1)).1:ℝ) ≤ T i)
    (cost : ∀ i, Clipped.cost (clipped (A i) e) ≤ T i)

include b₀ rows span plain outer cost

theorem paid_make : Paid F A (fun i => make (A i) e) T := by
  have z := (show Fixed F (fun y : Input F => sheet y e) by cases e <;> circuit).paid A b₀
  have k := z.seq (Issue.paid_key b₀ rows)
  have q := z.seq (Issue.paid_stage b₀ rows span outer)
  have w := (paid_clipped b₀ rows span outer e).seq (Clipped.pay_query cost)
  have r := (show Fixed F (fun _ : Input F =>
      ((fun _ _ : ℕ => (0:F)),(fun _ : ℕ => (0:F)))) by circuit).paid A b₀
  exact q.pair (((paid_stamp b₀ rows plain).pair (k.pair r)).pair w)

end NR15.Flag.Rotor

