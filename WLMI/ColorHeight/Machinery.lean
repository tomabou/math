import WLMI.ColorHeight.TimeSelect
import WLMI.ThreadBits.FitLaws
import WLMI.ThreadBits.SurveyMachine

/-! # Machine laws for one execution of the complete digit hierarchy -/
noncomputable section
namespace WLMI.ThreadBits.Digits
variable {K : Type} [Field K] [DecidableEq K]

structure Machinery (C : Machine K) (S : MM.Square) (i : ℕ) : Prop where
  laws : Laws C
  pull : Pull C
  branch : PullFalse C
  pair : Scanning.RunsPair C
  fit : FitLaws C
  ledger : ∀ k, ∃ q w, Ledger C k q w ∧ q ≤ GateBits.fee S (2*i) i k ∧
    w ≤ Model.pace (Scalar.rate S i)

end WLMI.ThreadBits.Digits
