import FastLDMI.Window.Ship.All

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Ship
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric Numeric.Dispatch Ferry Recode Dock
variable {T I W K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
  [DecidableEq W] [Field K]
  {B : Tree T W} {S : Chart T I K} {D E : MatrixD (Axes T I) W}
  {P : Tier.Book (Axes T I) K} {Y : Tier.Bin (Axes T I) K}
  {L M : Polar.Change (Axes T I) K}
  {x y z : Store (Axes T I) K} {F J : Finset W} {t : Finset T}
  {A : Mat (Axes T I) K} {X : Matrix (Axes T I) (Axes T I) K}
  {u c θ l : ℤ} {d n N : ℕ} {i j : T} {a : Axes T I}
  {R : Axes T I → Prop} {σ τ : W → ℕ}
  {h : Axes T I → Bool}
  {β : MM.Bank} {ε γ : ℝ}
open scoped Classical

variable {U : Type} [Fintype U] [DecidableEq U] {w : W}
    {C : Finset (Axes T I)} {e : U → Axes T I} {g : Axes T I → U}
    {s : Finset U} {v : Axis U} {p : U} {Y₀ : Store U K} {H H₀ : Polar.Change U K}
    {A₀ : Matrix U U K} {κ m b r : ℕ} {j₀ : ℤ}
    {y₀ : Numeric.Face T I K} {α : I → ℤ} {f : Tier.Install.Snapshot T I K}
    {data : LDMI.Check.Data T I} {order : List W}
    {Q : Arbor.Input (Axes T I) K}

variable [DecidableEq K] {w₀ : Axis W} {v₀ : Axis (Axes T I)} {t₀ : Axis T} {i₀ : Axis I}
open Shelf

variable {w₁ : W} {d₀ : W → ℕ} {q : W → Option ℕ}

variable [Fintype W]

def quote (w₀ : Axis W) (v₀ : Axis (Axes T I)) (β : MM.Bank)
    (x : Ruler.Input T I K W) :=
  let c := x.1
  let p := estimate w₀ v₀ β c.tree c.grid c.live.snap.tree c.live.active c.chosen x.2
  (⟨p.value,p.cost+steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.write,.write,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .write,.write,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.write,.write,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.write,.write]⟩ : Result (W → ℕ))

def individual (w₀ : Axis W) (v₀ : Axis (Axes T I)) (β : MM.Bank) :
    Scaling.Task (Ruler.Input T I K W) (W → ℕ) :=
  Stations.task fun x => Pulse.invoke (quote w₀ v₀ β x)

theorem individual_det (w₀ : Axis W) (v₀ : Axis (Axes T I)) (β : MM.Bank) :
    Scaling.Task.Deterministic (individual (K:=K) w₀ v₀ β) :=
  Stations.deterministic _

theorem individual_ok (a : Flight.Fleet β ε γ) (p : w₀.len ≤ 2*N) (m : v₀.len+1 ≤ N)
    (h₀ : N ≤ data.M^2) (h₁ : rate γ ε N ≤ κ)
    (all : ∀ e, e ∈ order) (h : Numeric.Valid A α B y₀)
    (_ : Tier.Panel.Actual A α y₀ f) (_ : Tier.Panel.Clean f)
    (q₀ : Global.Plain data.M B D y₀ f.tree)
    (z : Numeric.Query data B y₀ F true none)
    (_ : Global.picked data.M B D y₀.chart.live F) :
    ∃ d, Scaling.Task.Under (individual w₀ v₀ β)
        (Global.scene B D (Tier.Panel.display y₀ f) α F,B.limit none order) d (κ*N*data.M*N) ∧
      B.Width y₀.chart F true (B.limit none order) d := by
  obtain ⟨X,k⟩ := first h q₀ z
  obtain ⟨g,t⟩ := estimate_ok a p m h₀ h₁ all h k z
  refine ⟨_,⟨_,⟨rfl,rfl⟩,?_⟩,g⟩
  let d := estimate w₀ v₀ β B D f.tree y₀.chart.live F (B.limit none order)
  change 1 + (d.cost + 64) ≤ _
  exact (show 1 + (d.cost + 64) ≤ d.cost + 100 by omega).trans t

end Ship

end
end FastLDMI.Gliding
