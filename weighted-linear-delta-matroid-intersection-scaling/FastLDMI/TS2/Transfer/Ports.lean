import FastLDMI.TS2.Transfer.Activated
import FastLDMI.TS2.Transfer.Contact
import FastLDMI.TS2.Compress.Test

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2.Transfer
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
set_option synthInstance.maxSize 1800
variable {V U G K : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype U] [DecidableEq U] [Fintype G] [DecidableEq G]
  {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
  {X : Info V K} {h b i j : V} {r f : V → K} {t D : Finset V} {l : ℤ}
  {y : Store V K} {g : V → G} {heads : Heads g} {s : Shelf heads K}
open Gauge Activation
variable (a : Packet P h b f) (u : Arbor.Forest P All y L)
    (d : Genuine.Open P All y.toBed L X) (z : Floor y.q (Gauge.pull L f) l)

include a u

theorem portal (l : ℤ) :
    Link (tight y.q y.B) h b (Gauge.keep y.q l (Gauge.pull L f)) := by
  have g : Alt y.B := u.toSurface.skew (Span.all V) a.alt
  refine ⟨tight_alt g _,a.apart,?_,?_,?_⟩
  · ext j
    simp [tight_apply,a.none u]
  · simp [Gauge.keep,a.zero_at u _ a.one]
  simp [Gauge.keep,a.zero_at u _ a.two]

include d

theorem check (p : ∀ i, (board u.toSurface d).Label i) (l : ℤ) :
    accepts u.toSurface.ports (gate (latest y L b f l).toBed {h,b})
      ((board u.toSurface d).flags.virtual p) ↔
    (slots y.toBed X).Success (X.contact y.toBed id) (X.contact y.toBed id h)
      ((board u.toSurface d).selected p) (X.grade *ᵥ Gauge.keep y.q l (Gauge.pull L f)) := by
  have w := u.toSurface.isolated_at (show Singles P {h,b} from a.singles)
  have q := accepts_pair (board u.toSurface d) (portal a u l) w p
  rw [board_slots,board_rows] at q
  unfold gate
  change accepts _ (slide (tight (prices y.q b l) (y.B + Gauge.spoke b (Gauge.pull L f))) * _) _ ↔ _
  rw [a.resonance u]
  exact q


end
end FastLDMI.TS2.Transfer
