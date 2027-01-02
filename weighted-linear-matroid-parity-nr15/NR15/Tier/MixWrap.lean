import NR15.Tier.MixServe
/-! Use any large-star display with the matching physical labels.
Replacing the abstract response history leaves the numerical
frame and the handed-over thresholds unchanged. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}
open NR15.Flag.Ordered NR15.Root

namespace Desk
variable (d : Desk F) (gate : ℕ)
  {Q : d.H → Tagged F (Fin d.n) (Fin d.t.pairs)}
  (reg : Registered d.q d.c Q)
  {old : d.J → Ledger F d.n (Fin d.t.pairs)}
  (valid : Row.Valid old Q (warehouse d.x))
  {θ : ∀ i, Fin (old i).n → Fin d.n} {raw : Fin d.n → Fin d.n → F}
  {w : Mixed.Display F} {B : d.J → Prop}
  (shown : Mixed.Stored old B (warehouse d.x) θ raw w)

def blackMass (i : d.J) :=
  (Bands.rows (Bands.Level.row (cabinet (warehouse d.x)) d.n)
    (Bands.fiber (currentPin d.n (cabinet (warehouse d.x))) (pivot i))).card

theorem blackMass_eq (i : d.J) : d.blackMass i = Deal.rows (d.box i) :=
  (d.localize i).site.total

def combine (reg : Registered d.q d.c Q) (valid : Row.Valid old Q (warehouse d.x))
    (shown : Mixed.Stored old B (warehouse d.x) θ raw w)
    (e : ∀ i, B i ↔ gate < d.blackMass i) : Hybrid F where
  a := ⟨d.matching reg,gate⟩
  Q := Q
  reg := reg
  cal := d.named reg
  old := old
  valid := valid
  θ := θ
  raw := raw
  w := w
  shown := by
    have m : B = fun i => ¬ Deal.rows (d.box i) ≤ gate := by
      funext i
      exact propext ((e i).trans (by rw [d.blackMass_eq,not_le]))
    rw [m] at shown
    exact shown

end Desk

namespace BandCost
open NR15.Cost
theorem standard (b : Hybrid F) {d G R N : ℕ}
    (w : R = 2^20*(b.a.d.t.x.rows+1))
    (u : N = 2^20*(b.a.d.t.x.pairs+b.a.d.t.x.rows+1))
    (p : 0 < G) (g : G ≤ R) (h : b.a.gate = selectGate d R G) :
    Limits b d N R G :=
  ⟨w.ge,by omega,by omega,by omega,p,g,h⟩

end BandCost
end NR15.Tier.Market
