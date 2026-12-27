import WLMI.ThreadBits.RuntimeDirect
import WLMI.ThreadBits.RuntimeField
import WLMI.SetupHeight.Outside
import WLMI.WideBits.Trial

/-! # The actual compiler with all numerical machine hypotheses discharged -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
namespace WLMI.ThreadBits
open History Height Epilogue WLMI.Uniform FieldHeight
variable {R : Resources} {M e D : ℕ}

theorem ClosedBound.candidates (h : ClosedBound R M e) :
    Setup.CandidateBound R (leading R.q R.N M e) (exponent e) := by
  intro r n hr hs A B w x i
  let z := prepared A B w x i
  have hf := ThreadBits.scheduled hr R.N A B w
  obtain ⟨hk,hu,hj⟩ := uniform_fee R.q R.N M e _ hf
  have ht := inputTables (Matrix.of A) (Matrix.of B)
  have ha : Table rational (Matrix.of z.1) (matrixBits A B) := by
    unfold z
    rw [prepared_eq]
    exact ht.1.dummy true x
  have hb : Table rational (Matrix.of z.2.1) (matrixBits A B) := by
    unfold z
    rw [prepared_eq]
    exact ht.2.dummy false x
  refine ⟨(h.firstTwo hr (R.enough hr hs) z hf ha hb hk hu _).1,
    (h.firstTwo hr (R.enough hr hs) z hf ha hb hk hu _).2,?_⟩
  have hp : 0 < width R.N n := by unfold width Flag.Tiers.samples; omega
  have hd := Setup.prime_degree (width R.N n)
  apply h.third hr (R.enough hr hs) A B z hd.1.pos hd.2.le (Setup.degree_le hp) hf ha hb _ _ hk hj
  · unfold z
    rw [prepared_eq]
    exact (source_tables A B).1.dummy true x
  · unfold z
    rw [prepared_eq]
    exact (source_tables A B).2.dummy false x

theorem ClosedBound.polynomial {p : Setup.Compiler} (h : ClosedBound R M e)
    (hr : Setup.Routed p R) (hs : Setup.SmallSetup p)
    (ht : ∀ r n (A B : Tab ℚ r n) (w : Fin n → ℚ) (ξ : Tape p r n),
      (run p (WeightBits.input A B w) ξ).2 ≤ D * max 1 n * (max 1 r)^3) :
    PolynomialBits p :=
  hr.polynomial hs ht (Setup.combine h.candidates (WideBits.wide R))


theorem ClosedChecks.polynomial {f : ℕ → ℕ} {D : ℕ} {p : Setup.Compiler}
    (h : ClosedChecks R f) (hf : Poly f) (hr : Setup.Routed p R) (hs : Setup.SmallSetup p)
    (ht : ∀ r n (A B : Tab ℚ r n) (w : Fin n → ℚ) (ξ : Tape p r n),
      (run p (WeightBits.input A B w) ξ).2 ≤ D * max 1 n * (max 1 r)^3) :
    PolynomialBits p := by
  obtain ⟨M,e,hc⟩ := h.bound hf
  exact hc.polynomial hr hs ht

end WLMI.ThreadBits
