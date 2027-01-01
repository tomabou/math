import FastLDMI.Global.Manual.Catalog
import FastLDMI.Global.Finder.Preserves

/-! # Concrete persistent payload and the table service -/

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

abbrev Payload (V W K : Type) :=
  Manual.Script V W K × Manual.Book V K × Slate.Register V W K × Matrix W W K × Matrix W W K

/-- The length tag erases the number of auxiliary slots when storing the
cache between calls.  The matrix, its transpose, and all records remain
ordinary arrays and lists. -/
abbrev Cargo (T I K : Type) :=
  Option (Σ n : ℕ, Payload (Axes T I) (Axes T I ⊕ Fin n) K)

abbrev Extra (T I K : Type) := (Square T I K × Mat (Axes T I) K) × Cargo T I K
abbrev Packet (T I K : Type) := Memory T I K × Extra T I K

def Packet.band (p : Packet T I K) : Band T I K := (p.1,p.2.1)

def packet (y : Face T I K) (U : Store (Axes T I) K) (G : Square T I K) (w : Cargo T I K) :
    Packet T I K := (display y (Panel.ordinary y U),(G,y.chart.mat),w)

structure Rack (T I K : Type) where
  rebuild : Scaling.Task (Store (Axes T I) K × Mat (Axes T I) K) (Square T I K × Cargo T I K)
  watch : (I → ℤ) → Scaling.Task (Packet T I K) (Packet T I K)
  batch : (I → ℤ) → Scaling.Task (Packet T I K) (Packet T I K)
  update : Finset T → Store (Axes T I) K → Cargo T I K → Pulse (Cargo T I K)
  ready : Face T I K → Store (Axes T I) K → Cargo T I K → Prop
  balance : Cargo T I K → ℕ

def Rack.accrued (p : Rack T I K) (x : Option (Extra T I K)) : ℕ :=
  x.elim 0 (fun w => p.balance w.2)

structure Rack.Output (h : Rack T I K) (M : ℕ) (B : Numeric.Tree T W) (D : MatrixD (Axes T I) W)
    (U : Store (Axes T I) K) (y : Face T I K) (p : Packet T I K) : Prop where
  ordinary : High.Output M B D U y p.band
  cache : h.ready y p.1.snap.tree p.2.2

open Finder.Path

structure Rack.Serves (h : Rack T I K) (W : Type) (data : Data T I)
    (N R τ fee : ℕ) : Prop where
  build_det : h.rebuild.Deterministic
  watch_det : ∀ α, (h.watch α).Deterministic
  batch_det : ∀ α, (h.batch α).Deterministic
  build : ∀ {A : Mat (Axes T I) K} {α : I → ℤ} {B : Numeric.Tree T W} {D y U},
    Numeric.Valid A α B y → Panel.Anchor A y → Base B D y U →
    Bounded data.M R U → 128*data.M < y.chart.live.card →
    (∀ i, (y.marks i).seen = none) →
    ∃ G w t, h.rebuild (U,y.chart.mat) (G,w) t ∧
      t + h.balance w ≤ fee*N ∧ FullTable y U G ∧ h.ready y U w
  watch : ∀ {A : Mat (Axes T I) K} {α : I → ℤ} {B : Numeric.Tree T W} {D y U G w},
    Numeric.Valid A α B y → Panel.Anchor A y → Base B D y U → FullTable y U G →
    h.ready y U w → Bounded data.M R U → 128*data.M < y.chart.live.card →
    (∀ i, (y.marks i).seen = none) →
    ∃ p t, h.watch α (packet y U G w) p t ∧
      h.Output data.M B D U (y.watch univ) p ∧
      t + (charge data.M R τ p.1.snap.tree + h.balance p.2.2) ≤
        (charge data.M R τ U + h.balance w) + fee*N
  batch : ∀ {A : Mat (Axes T I) K} {α : I → ℤ} {B : Numeric.Tree T W} {D y U G w},
    Numeric.Valid A α B y → Panel.Anchor A y → Base B D y U → FullTable y U G →
    h.ready y U w → Bounded data.M R U → 128*data.M < y.chart.live.card →
    Chart.Seen y.marks y.origin → (∀ e, y.chart.tight ∅ e → e = ∅) →
    ∃ p t y' r, h.batch α (packet y U G w) p t ∧
      Face.Marked data y start y' r ∧ h.Output data.M B D U y' p ∧
      t + (charge data.M R τ p.1.snap.tree + h.balance p.2.2) ≤
        (charge data.M R τ U + h.balance w) + fee*Dispatch.upper data.M r
  update : ∀ {A : Mat (Axes T I) K} {α : I → ℤ} {B B' : Numeric.Tree T W} {D E y U Y G J w δ},
    Numeric.Valid A α B y → Base B D y U → FullTable y U G →
    Numeric.Valid A α B' (y.raise δ) → Base B' E (y.raise δ) Y → FullTable (y.raise δ) Y J →
    h.ready y U w → (128*data.M < y.chart.live.card → Bounded data.M R U) →
    Shift data.M U Y 2 → (∀ i, Loss 4 (path univ U i) (path univ Y i)) →
    let p := h.update y.chart.live Y w
    h.ready (y.raise δ) Y p.val ∧ p.time + h.balance p.val ≤ h.balance w + fee*data.M

end
end FastLDMI.Global
