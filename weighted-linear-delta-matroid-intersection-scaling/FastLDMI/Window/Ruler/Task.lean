import FastLDMI.Window.Ruler.Cohort
import FastLDMI.Window.Stations.Task

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Ruler
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric Numeric.Dispatch Ferry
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

variable {α : I → ℤ} {y₀ : Numeric.Face T I K} {δ : T → ℤ} {p : I → Scaling.Mark}
    {κ k m r j₀ : ℕ} {q : W → Option ℕ} {bound : Option ℕ}
    {v₀ : W} {g : ℤ} {order : List W}
    {v : Axis (Axes T I)} {t₀ : Axis T} {w : Axis W} {i₀ : Axis I}
    {f : Tier.Install.Snapshot T I K} {z₀ : Zone} {data : LDMI.Check.Data T I}

variable {ask : ℕ → Result ℕ} {fuel j₁ : ℕ}

variable [DecidableEq K] {u₀ : ℕ}

open Tier.Panel (Actual)
open Numeric.Dynamic
variable {a' : W → ℕ}

abbrev Input (T I K W : Type) := Global.Scene T I K W × (W → Option ℕ)

def quoteAll (w : Axis W) (i₀ : Axis I) (t₀ : Axis T) (v : Axis (Axes T I))
    (β : MM.Bank) (x : Input T I K W) :=
  let c := x.1
  let z := compute w i₀ t₀ v β c.tree c.live.snap c.live.active c.digits c.live.marks
    c.live.price c.chosen x.2
  (⟨z.value,z.cost+steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.write]⟩ : Result (W → ℕ))

def task (w : Axis W) (i₀ : Axis I) (t₀ : Axis T) (v : Axis (Axes T I))
    (β : MM.Bank) (_ : Zone) : Scaling.Task (Input T I K W) (W → ℕ) :=
  Stations.task fun x => Pulse.invoke (quoteAll w i₀ t₀ v β x)

theorem deterministic (w : Axis W) (i₀ : Axis I) (t₀ : Axis T) (v : Axis (Axes T I))
    (β : MM.Bank) (z₀ : Zone) : Scaling.Task.Deterministic (task (K:=K) w i₀ t₀ v β z₀) :=
  Stations.deterministic _

theorem task_ok (a₀ : Flight.Fleet β ε γ)
    (h : Dimensions w i₀ t₀ v N) (g₀ : N ≤ data.M^2)
    (all : ∀ e, e ∈ order) (a : Numeric.Valid A α B y₀) (g : Actual A α y₀ f)
    (e : Global.Low data.M B D y₀ z₀ f) (p : Query data B y₀ F false z₀.cap)
    (u₀ : ℕ) (c₀ : rate γ ε N ≤ κ) :
    ∃ d l, task w i₀ t₀ v β z₀
        (Global.scene B D (Tier.Panel.display y₀ f) α F,B.limit z₀.cap order) d l ∧
      B.Width y₀.chart F false (B.limit z₀.cap order) d ∧
      ∀ i ∈ F, l ≤ κ*N*data.M*breadth data.M u₀ z₀ (d i) := by
  obtain ⟨q,r⟩ := compute_ok a₀ h g₀ all a g e p u₀
  refine ⟨_,_,⟨rfl,rfl⟩,q,?_⟩
  intro i k
  rw [Pulse.invoke_time]
  let z := compute w i₀ t₀ v β B f y₀.chart.live α y₀.marks y₀.chart.price F (B.limit z₀.cap order)
  change 1+(z.cost+39) ≤ κ*N*data.M*breadth data.M u₀ z₀ (z.value i)
  rw [show 1+(z.cost+39) = z.cost+40 by omega]
  exact (r _ k).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ c₀)))

end Ruler

end
end FastLDMI.Gliding
