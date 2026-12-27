import WLMI.NumberHeight.Supply
import WLMI.ThreadBits.RuntimeCandidates
import WLMI.ThreadBits.PreparedSource
import WLMI.ColorHeight.AllTerms

/-! # Discharging the local arithmetic bounds along every timed call -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
namespace WLMI.ThreadBits
open Epilogue History
variable {R : Resources}

theorem Sourced.closed (h : Sourced R) : ∃ f, Poly f ∧ ClosedChecks R f := by
  obtain ⟨g,hg,G⟩ := Indexing.supply h (Digits.stockFee_poly R.f R.w R.m R.q R.D)
  refine ⟨_,Digits.totalFee_poly R.f R.w R.m R.q R.D hg,?_⟩
  intro r n hr hg K _ _ C D k H O root _ hn hs
  have u : Mixed.Stock C ⟨O.s,hs⟩ (Digits.stockFee R.f R.w R.m R.q R.D k) (g k) (Setup.stock R n) :=
    G C D hr hn (show 1 ≤ k by have := root.pos; omega) root.loss ⟨O.s,hs⟩ root.letters
  exact Digits.uniform H root hs u (le_refl _)

theorem Sourced.polynomial (h : Sourced R)
    {p : Setup.Compiler} {D : ℕ} (hr : Setup.Routed p R) (hs : Setup.SmallSetup p)
    (ht : ∀ r n (A B : Tab ℚ r n) (w : Fin n → ℚ) (ξ : Tape p r n),
      (run p (WeightBits.input A B w) ξ).2 ≤ D * max 1 n * (max 1 r)^3) :
    PolynomialBits p := by
  obtain ⟨f,hf,hc⟩ := h.closed
  exact hc.polynomial hf hr hs ht

end WLMI.ThreadBits
