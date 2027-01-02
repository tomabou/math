import NR15.Flag.ReplayPower
/-! The work measure of the concrete arm evaluator. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Replay
open NR53 NR15.Run NR15.Flag.Numerical Finset Module
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {i j k l n m o p t r h K L u a b v : ℕ} {δ T : ℝ}
    {ι : Type}


theorem words (z : Journal.Book F) :
    ((Journal.probes z).1:ℝ)*r+Journal.depth z+Debt.words δ z r u v =
      slope (Journal.probes z).1 r (Journal.depth z) (Journal.exponent z) u v
        (↑(min (Journal.probes z).1 r)^δ) := by
  unfold Debt.words Journal.limit Journal.labour Journal.factor Merge.price slope labour
  push_cast
  ring

theorem rotor (q : 0 < δ) (x : Rotor.Reel F) (z : Rotor.Params)
    (s : Bound z.1.1 r x.1 z.2.2 u v L K)
    (a : 0 < z.2.1) (b : min z.1.1 r ≤ z.2.1*z.2.1) :
    Rotor.charge δ x z r u v ≤ fee δ z.2.1 L K :=
  (words (Rotor.book x z)).trans_le (s.price q a b)

end NR15.Flag.Aux.Replay

