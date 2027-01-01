import FastLDMI.Tier.Lower.Clip
import FastLDMI.Window.Numeral.Site
import FastLDMI.Distance.Light
import FastLDMI.Meter.High
import FastLDMI.Numeric.Dynamic.UpperAttempt

/-! # Interface for the complete table and the two marked operations -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff

namespace FastLDMI.Global

open Scaling Numeric Numeric.Dispatch Numeric.Dynamic Polar Arbor Tier Tier.Panel
  Tier.Install Tier.Service Tier.Tail Distance Gliding.Numeral

noncomputable section

variable {T I K W : Type} [Field K] [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    {A A' : Mat (Axes T I) K} {α : I → ℤ} {B : Numeric.Tree T W}
    {y y' : Face T I K} {f f' : Tier.Install.Snapshot T I K}
    {U U' : Store (Axes T I) K} {x x' : Memory T I K}
    {D D' : MatrixD (Axes T I) W}
    {N M u γ κ R d ρ τ fee : ℕ}

abbrev Square (T I K : Type) := Matrix (Axes T I) (Axes T I) K

abbrev Band (T I K : Type) := Memory T I K × Square T I K × Mat (Axes T I) K

def allRows (T I : Type) [Fintype T] [Fintype I] := Fintype.card (Axes T I)+1

def charge (M R τ : ℕ) (U : Store (Axes T I) K) :=
  τ * (Meter.energy (M^2) R univ (Meter.top M univ U)).toNat

def FullTable (y : Face T I K) (U : Store (Axes T I) K) (G : Square T I K) : Prop :=
  ∃ L, Forest (plant y.chart) All U L ∧ G = Table.inBasis L (-(plant y.chart).mat)

def Bounded (M R : ℕ) (U : Store (Axes T I) K) := Meter.Cap M univ U (R*M)

structure Base (B : Numeric.Tree T W) (D : MatrixD (Axes T I) W) (y : Face T I K)
    (U : Store (Axes T I) K) : Prop where
  ordinary : Ordinary y U
  clipped : Tier.Normal (allRows T I) .empty All U
  grid : Grid (twice B) y.chart.live D
  located : (site (K:=K) (twice B) D).accepts U

structure High (T I K : Type) where
  rebuild : Scaling.Task (Store (Axes T I) K × Mat (Axes T I) K) (Square T I K)
  watch : (I → ℤ) → Scaling.Task (Band T I K) (Band T I K)
  batch : (I → ℤ) → Scaling.Task (Band T I K) (Band T I K)

def Shift (M : ℕ) (U U' : Store (Axes T I) K) (q : ℤ) :=
  Meter.Shift univ (Meter.top M univ U) (Meter.top M univ U') q

structure High.Output (M : ℕ) (B : Numeric.Tree T W) (D : MatrixD (Axes T I) W)
    (U : Store (Axes T I) K) (y : Face T I K) (p : Band T I K) : Prop where
  exposed : p.1 = display y (Panel.ordinary y p.1.snap.tree)
  base : Base B D y p.1.snap.tree
  table : FullTable y p.1.snap.tree p.2.1
  current : p.2.2 = y.chart.mat
  strict : ∀ e, y.chart.tight ∅ e → e = ∅
  shifts : Shift M U p.1.snap.tree 0

/-- Both marked calls take exactly the runtime data. The chart, valid
placement and heights are used in the proof only. -/
structure High.Serves (h : High T I K) (W : Type) (data : Data T I)
    (N R τ fee : ℕ) : Prop where
  build_det : h.rebuild.Deterministic
  watch_det : ∀ α, (h.watch α).Deterministic
  batch_det : ∀ α, (h.batch α).Deterministic
  build : ∀ {A : Mat (Axes T I) K} {α : I → ℤ} {B : Numeric.Tree T W} {D y U},
    Numeric.Valid A α B y → Panel.Anchor A y → Base B D y U →
    Bounded data.M R U → 128*data.M < y.chart.live.card →
    ∃ G, Scaling.Task.Under h.rebuild (U,y.chart.mat) G (fee*N) ∧ FullTable y U G
  watch : ∀ {A : Mat (Axes T I) K} {α : I → ℤ} {B : Numeric.Tree T W} {D y U G},
    Numeric.Valid A α B y → Panel.Anchor A y → Base B D y U → FullTable y U G →
    Bounded data.M R U → 128*data.M < y.chart.live.card →
    (∀ i, (y.marks i).seen = none) →
    ∃ p t, h.watch α (display y (Panel.ordinary y U),G,y.chart.mat) p t ∧
      High.Output data.M B D U (y.watch univ) p ∧
      t + charge data.M R τ p.1.snap.tree ≤ charge data.M R τ U + fee*N
  batch : ∀ {A : Mat (Axes T I) K} {α : I → ℤ} {B : Numeric.Tree T W} {D y U G},
    Numeric.Valid A α B y → Panel.Anchor A y → Base B D y U → FullTable y U G →
    Bounded data.M R U → 128*data.M < y.chart.live.card → Chart.Seen y.marks y.origin →
    (∀ e, y.chart.tight ∅ e → e = ∅) →
    ∃ p t y' r, h.batch α (display y (Panel.ordinary y U),G,y.chart.mat) p t ∧
      Face.Marked data y start y' r ∧ High.Output data.M B D U y' p ∧
      t + charge data.M R τ p.1.snap.tree ≤ charge data.M R τ U + fee*Dispatch.upper data.M r

end
end FastLDMI.Global
