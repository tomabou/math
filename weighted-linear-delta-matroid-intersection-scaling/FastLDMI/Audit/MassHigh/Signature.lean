import FastLDMI.Audit.Mass.Basic
import FastLDMI.Global.Pack

/-! # Bounding the sum of unsigned physical prices in high commands -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Audit.Mass
open Global Scaling Numeric Numeric.Dispatch Numeric.Dynamic Polar Arbor Tier Tier.Panel
  Tier.Install Tier.Service Tier.Tail Distance Gliding.Numeral
noncomputable section
set_option maxHeartbeats 180000
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3700

variable {T I K : Type} [Field K] [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]

structure High (g : Rack T I K) (W : Type) (data : Data T I) (N R : ℕ) : Prop where
  watch : ∀ {A : Mat (Axes T I) K} {α : I → ℤ} {B : Numeric.Tree T W} {D y U G w},
    Numeric.Valid A α B y → Panel.Anchor A y → Base B D y U → FullTable y U G →
    g.ready y U w → Bounded data.M R U → 128*data.M < y.chart.live.card →
    (∀ i, (y.marks i).seen = none) →
    ∀ {p t}, g.watch α (packet y U G w) p t →
      mass p.1.snap.tree.q ≤ mass U.q + 32*(N:ℤ)^3
  batch : ∀ {A : Mat (Axes T I) K} {α : I → ℤ} {B : Numeric.Tree T W} {D y U G w},
    Numeric.Valid A α B y → Panel.Anchor A y → Base B D y U → FullTable y U G →
    g.ready y U w → Bounded data.M R U → 128*data.M < y.chart.live.card →
    Chart.Seen y.marks y.origin → (∀ e, y.chart.tight ∅ e → e = ∅) →
    ∀ {p t}, g.batch α (packet y U G w) p t →
      mass p.1.snap.tree.q ≤ mass U.q + 32*(N:ℤ)^3

end
end FastLDMI.Audit.Mass
