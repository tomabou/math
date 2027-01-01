import FastLDMI.Window.Convoy.Rate

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Convoy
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

variable {o : Ship.Packet (Axes T I) K} {X₀ X₁ X₂ : Matrix (Axes T I) (Axes T I) K}
  {Y : Store (Axes T I) K} {F₀ : Finset W}
open Ship

variable {jobs : W → Option (Ship.Packet (Axes T I) K)} {l₀ : List W}

def perform (w₀ : Axis W) (v₀ : Axis (Axes T I)) (seed : T) (β : MM.Bank)
    (x : Global.Scene T I K W × (W → ℕ)) :=
  let c := x.1
  let b := book w₀ v₀ β c.tree c.grid c.live.snap.tree c.live.active c.chosen x.2
  let r := seq v₀ c.live.snap.tree c.chosen b.value w₀.indices
  let d := Global.Sweep.doubled w₀ v₀ c.tree seed x.2 c.grid
  (⟨(r.value,d.val),b.cost+r.cost+d.time+
    steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.write,.write,
      .read,.read,.read,.read,.read,.read,.read,.read,.write,.write,
      .read,.read,.read,.read,.read,.read,.read,.read,.write,.write,
      .read,.read,.read,.read,.read,.read,.read,.read,.write,.write,
      .read,.read,.read,.read,.read,.read,.read,.read,.write,.write,
      .read,.read,.read,.read,.read,.read,.read,.read,.write,.write,
      .read,.read,.read,.read,.read,.read,.read,.read,.write,.write,
      .read,.read,.read,.read,.read,.read,.read,.read,.write,.write,
      .read,.read,.read,.read,.read,.read,.read,.read,.write,.write,
      .read,.read,.read,.read,.read,.read,.read,.read,.write,.write]⟩ : Result (Global.Moved T I K W))

def advance (w₀ : Axis W) (v₀ : Axis (Axes T I)) (seed : T) (β : MM.Bank) :
    Scaling.Task (Global.Scene T I K W × (W → ℕ)) (Global.Moved T I K W) :=
  Stations.task fun x => Pulse.invoke (perform w₀ v₀ seed β x)

theorem advance_det (w₀ : Axis W) (v₀ : Axis (Axes T I)) (seed : T) (β : MM.Bank) :
    Scaling.Task.Deterministic (advance (K:=K) w₀ v₀ seed β) :=
  Stations.deterministic _

theorem advance_ok (a : Flight.Fleet β ε γ) (p : w₀.len ≤ 2*N) (m : v₀.len+1 ≤ N)
    (seed : T) (h₀ : N ≤ data.M^2) (h₁ : Ship.rate γ ε N ≤ κ)
    (all : ∀ e, e ∈ order) (h : Numeric.Valid A α B y₀)
    (_ : Tier.Panel.Actual A α y₀ f) (_ : Tier.Panel.Clean f)
    (q₀ : Global.Plain data.M B D y₀ f.tree)
    (z : Numeric.Query data B y₀ F true none)
    (c : Global.picked data.M B D y₀.chart.live F)
    (width : B.Width y₀.chart F true (B.limit none order) σ) :
    ∃ U' D', Scaling.Task.Under (advance w₀ v₀ seed β)
        (Global.scene B D (Tier.Panel.display y₀ f) α F,σ) (U',D') (κ*N*data.M*N) ∧
      Global.Plain data.M (B.shorten σ) D' (y₀.raise (B.prices σ)) U' ∧
      (128*data.M < y₀.chart.live.card → Global.Shift data.M f.tree U' 0) := by
  obtain ⟨X,k⟩ := Ship.first h q₀ z
  obtain ⟨_,l,r⟩ := Ruler.independent z
  have legal := width.legal all r
  obtain ⟨e,u⟩ := book_ok a p m k all h₀ z width
  have j := seq_ok k l r c (twice_legal legal) e w₀.nodup
  have t : w₀.indices.toFinset ∩ F = F :=
    inter_eq_right.mpr (fun i _ => List.mem_toFinset.mpr (w₀.contains i))
  dsimp only at j
  rw [t] at j
  obtain ⟨L,g,y⟩ := j
  refine ⟨_,_,⟨_,⟨rfl,rfl⟩,?_⟩,finish w₀ v₀ seed k legal width g,g.shift⟩
  exact fees k l p m h₀ u y
    (Global.Sweep.doubled_time w₀ v₀ seed σ D k.valid.shape (by omega) p (by omega)) h₁

end Convoy

end
end FastLDMI.Gliding
