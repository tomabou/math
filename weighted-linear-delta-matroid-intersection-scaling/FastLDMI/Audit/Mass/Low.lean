import FastLDMI.Audit.Mass.Drift
import FastLDMI.Window.Ruler.Low

/-! # Common lower movement in the actual window search -/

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

open Tier.Panel (Actual)
open Numeric.Dynamic Ferry Ruler

variable [DecidableEq K]

theorem low (a₀ : Flight.Fleet β ε γ) (seed : T)
    (h : v.len ≤ N)
    (o : ∀ e, e ∈ order) (a : Numeric.Valid A α B y₀) (g : Actual A α y₀ f)
    (e : Global.Low data.M B D y₀ z₀ f) (p : Query data B y₀ F false z₀.cap)
    (y : B.Width y₀.chart F false (B.limit z₀.cap order) σ)
    (run : Ruler.low w₀ t₀ v seed β z₀
        (Global.scene B D (Tier.Panel.display y₀ f) α F,σ) (x,E) d)
    (bound : ∀ i ∈ F, (σ i : ℤ) ≤ u) :
    mass x.q ≤ mass f.tree.q + Fintype.card (Axes T I) * (4*u) := by
  obtain ⟨⟨i,hi⟩,_,j⟩ := independent p
  obtain ⟨P,L,θ,q₀,m₀⟩ := guide_low a g e (fun _ k => y.bound_cap hi k)
  have k : (twice B).Legal (duration F (2*(σ i:ℤ)).toNat) := by
    rw [show (2*(σ i:ℤ)).toNat = 2*σ i by omega,←double_duration,←shared_eq y i hi]
    exact twice_legal (y.legal o j)
  obtain ⟨b,_⟩ := Ferry.service t₀ w₀ v q₀ a₀ h k (by omega) m₀
  obtain ⟨M,X,r,_⟩ := b.history
  have l := first_eq y i hi w₀.indices (w₀.contains i)
  have z : (Ferry.launch t₀ w₀ v β B f y₀.chart.live F (2*(σ i : ℤ))).value.2.1 = x := by
    rw [←l]
    exact congrArg Prod.fst run.1
  rw [z] at r
  rw [show 4*u = 2*(2*u) by ring]
  have h₁ := bound i hi
  refine travel r (b.bound.trans (by omega)) ?_
  intro j
  change |height (2*(σ i:ℤ)) (dead I y₀.chart.live) f.tree.q j - f.tree.q j| ≤ _
  unfold height
  split <;> exact abs_le.mpr (by constructor <;> omega)


end
end FastLDMI.Audit.Mass
