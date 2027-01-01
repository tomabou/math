import WLMI.ThreadBits.LongRun
import WLMI.ThreadBits.Ordinary

/-! # From local operand bounds to all trajectories of the prepared program -/
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
namespace WLMI.ThreadBits
open History Height Epilogue Skin.Final FieldHeight LV
open Twin (world)
variable {R : Resources} {f : ℕ → ℕ}

/-- Only local code checks remain. No hypothesis here concerns a recursive
call, a bound on a successful outcome or a distribution of outcomes. -/
def LocalChecks (R : Resources) (f : ℕ → ℕ) : Prop :=
  ∀ {r n} (_ : Domain r n) (_ : Thick r n) {K : Type} [Field K] [DecidableEq K]
    (C : Machine K), Laws C → ∀ (k : ℕ) (O : Origin K (width R.N n) (rank r)),
    Roots C O k → r ≤ k → Dummy.size r n ≤ k → Flag.Distinct O.s →
    LongTerms C O R.f R.w R.m R.q R.D (f k) k (Setup.stock R n)

theorem LocalChecks.recursive (h : LocalChecks R f) : Recursive R f := by
  intro r n hr hg K _ _ C L k O ho hk hn hs
  have H := h hr hg C L k O ho hk hn hs
  have ht := H.solve (R.rates hr) (hr.region hg R.N) hn (by decide : 100 ≤ 100) hr.size
  exact ht.check

theorem LocalChecks.bound (h : LocalChecks R f) (hf : Poly f) :
    ∃ M e, SolverBound R M e := Recursive.bound (LocalChecks.recursive h) hf

theorem LocalChecks.polynomial {D : ℕ} {p : Setup.Compiler}
    (h : LocalChecks R f) (hf : Poly f) (hr : Setup.Routed p R) (hs : Setup.SmallSetup p)
    (ht : ∀ r n (A B : Tab ℚ r n) (w : Fin n → ℚ) (ξ : Tape p r n),
      (run p (WeightBits.input A B w) ξ).2 ≤ D * max 1 n * (max 1 r)^3) :
    PolynomialBits p :=
  Recursive.polynomial (LocalChecks.recursive h) hf hr hs ht

end WLMI.ThreadBits
