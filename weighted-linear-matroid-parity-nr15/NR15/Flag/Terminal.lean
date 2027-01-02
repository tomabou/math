import NR15.Flag.Repeat
import NR53.UncutIssued
import NR53.SanderlingBuilt

/-! The terminal regime of a digit, including numerical algorithm selection. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Flag.Station
open NR53 NR53.Branched NR53.Phys NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F] {δ : ℝ} {I : Type*}
  {T : I → Digit.Stage F} {X : I → Digit.Frame F} {H N E B : I → ℕ}

theorem run (d : 0 < δ) (u : ∀ i, Starts (T i) (X i) (H i) (N i) (B i))
    (p : ∀ i, B i*B i ≤ H i*E i) :
    Paced F (fun i => source (T i) (X i) (H i))
      (fun i => Digit.bare (close d (T i) (X i) (H i)))
      (fun i => allowance δ (T i) (H i) (N i) (E i))
      (fun i => logFactor (200 * N i)) := by
  obtain ⟨j⟩ := issuer F
  obtain ⟨engine⟩ := Timeline.Track.Wide.numerical j d
  exact paid_close engine d u p

end NR15.Flag.Station
