import WLMI.ThreadBits.RuntimeBase

/-! # Number and digit invariants on the coordinate route -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
namespace WLMI.ThreadBits
open History Height Epilogue WLMI.Uniform WLMI.Scalar FieldHeight
variable {R : Resources} {r n d k j e M : ℕ}

theorem ClosedBound.third (h : ClosedBound R M e)
    (hr : Domain r n) (hg : Thick r n) (A B : Tab ℚ r n) (x : Input ℚ r (Dummy.size r n))
    (hd : 0 < d) (hl : width R.N n ≤ d) (hh : d ≤ 2*width R.N n)
    (hf : Fits r (Dummy.size r n) (matrixBits A B) d (width R.N n) k)
    (ha : Table rational (Matrix.of x.1) (matrixBits A B))
    (hb : Table rational (Matrix.of x.2.1) (matrixBits A B))
    (hdx : Table (syntaxGauge (Source A B)) (Matrix.of x.1) 1)
    (hfx : Table (syntaxGauge (Source A B)) (Matrix.of x.2.1) 1)
    (hk : k ≤ j) (hu : GateBits.fee R.q d (matrixBits A B) (M*k^e) ≤ j) (u : ℕ)
    (a : Roll d) :
    Setup.Limited j u (rollTrial (Setup.book R hr hg) R.q hd)
      (.prod (Twin.inputValue x) ((rollRel d).repr a)) := by
  let _ : NeZero d := ⟨hd.ne'⟩
  obtain ⟨E,f,alg,⟨g⟩⟩ := ticket_field (ticket d a) hd
  have h₁ : 1 ≤ k := le_trans (by decide) hf.pos
  have h₂ := hf.bits.trans hk
  apply GateBits.roll_ready A B x a g hl hh (more_table ha h₂) (more_table hb h₂)
    (hf.pos.trans hk) hu
  exact h hr hg (GateBits.machine g R.q A B (GateBits.fits_rate R.q hh))
    (Indexing.coordinates g R.q A B (GateBits.fits_rate R.q hh)) (letters g.b hl) (convertInput (inclusion g.b) x)
    k (Digits.Machinery.third g R.q A B hh hf.width hf.bits) hf.pos hf.rows hf.cols hf.width hf.loss (more_table (lift_table g hdx) h₁)
    (more_table (lift_table g hfx) h₁) (more_letters (letter_height _ g hl) hf.width) (Scalar.unique hl) u

end WLMI.ThreadBits
