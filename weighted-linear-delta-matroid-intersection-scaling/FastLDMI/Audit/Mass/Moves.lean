import FastLDMI.Audit.Mass.Basic
import FastLDMI.Global.Sprint.Service

/-! # Numerical postcondition of the three price movements -/

open Matrix Finset LDMI Sum
namespace FastLDMI.Audit.Mass
open Polar Arbor Gliding Distance Numeric Numeric.Dispatch
noncomputable section
set_option maxHeartbeats 410000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

variable {T I W K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
  [DecidableEq W] [Field K]
  {B : Numeric.Tree T W} {S : Chart T I K} {D E : MatrixD (Axes T I) W}
  {P : Tier.Book (Axes T I) K} {Y : Tier.Bin (Axes T I) K}
  {L M : Polar.Change (Axes T I) K}
  {x y z : Store (Axes T I) K} {F J : Finset W} {t : Finset T}
  {A : Mat (Axes T I) K} {X : Matrix (Axes T I) (Axes T I) K}
  {u c θ l : ℤ} {d n N : ℕ} {i j : T} {a : Axes T I}
  {R : Axes T I → Prop} {σ τ : W → ℕ}
  {β : MM.Bank} {ε γ : ℝ}
  {α : I → ℤ} {y₀ : Numeric.Face T I K} {order : List W}
  {v : Axis (Axes T I)} {t₀ : Axis T} {w₀ : Axis W}
  {f : Tier.Install.Snapshot T I K} {z₀ : Zone} {data : LDMI.Check.Data T I}

open Global Numeric.Dynamic
open Tier.Panel (Actual display)

structure Moves (o : Global.Motion T I K W) (data : LDMI.Check.Data T I)
    (order : List W) (N : ℕ) : Prop where
  low : ∀ {A α B D y₀ f z₀ F σ x E d} {u : ℤ},
    Numeric.Valid A α B y₀ → Actual A α y₀ f →
    Global.Low data.M B D y₀ z₀ f → Numeric.Query data B y₀ F false z₀.cap →
    B.Width y₀.chart F false (B.limit z₀.cap order) σ →
    o.low z₀ (Global.scene B D (display y₀ f) α F,σ) (x,E) d →
    (∀ i ∈ F, (σ i : ℤ) ≤ u) →
    mass x.q ≤ mass f.tree.q + Fintype.card (Axes T I) * (4*u)
  high : ∀ {A α B D y₀ x G F σ y E H d},
    Numeric.Valid A α B y₀ → Base B D y₀ x → FullTable y₀ x G →
    Numeric.Query data B y₀ F false (some 1) →
    B.Width y₀.chart F false (B.limit (some 1) order) σ →
    o.high (Sprint.request B D x G y₀ α F σ) ((y,E),H) d →
    mass y.q ≤ mass x.q + Fintype.card (Axes T I) * (2:ℤ)
  advance : ∀ {A α B D y₀} {f : Tier.Install.Snapshot T I K} {F σ x E d} {u : ℤ},
    Numeric.Valid A α B y₀ → Global.Plain data.M B D y₀ f.tree →
    Numeric.Query data B y₀ F true none → Global.picked data.M B D y₀.chart.live F →
    B.Width y₀.chart F true (B.limit none order) σ →
    o.advance (Global.scene B D (display y₀ f) α F,σ) (x,E) d →
    0 ≤ u → (∀ i ∈ F, (σ i : ℤ) ≤ u) →
    mass x.q ≤ mass f.tree.q + (2*N:ℤ) * (Fintype.card (Axes T I) * (4*u))


end
end FastLDMI.Audit.Mass
