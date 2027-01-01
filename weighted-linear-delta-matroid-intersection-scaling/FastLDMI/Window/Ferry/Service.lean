import FastLDMI.Window.Ferry.Launch

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Ferry
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric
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

variable {δ : Motion.Decision (Axes T I) K} {s : Scan.State (H (Axes T I)) K}
    {y₀ : Numeric.Face T I K} {r₀ : Tier.Record I} {α : I → ℤ}

variable {f : Tier.Install.Snapshot T I K} {g : ℤ} {v₀ : W}
open Tier.Panel (Actual)

variable {κ : ℕ} {out : Epoch.Output (Axes T I) K}

open Pulse hiding steps
variable [DecidableEq K] {v : Axis (Axes T I)} {t₀ : Axis T} {w : Axis W}

open Numeric.Dispatch

def rate (γ ε : ℝ) (N : ℕ) := Epoch.rate γ ε N + 350

def charge (γ ε : ℝ) (N n : ℕ) (u : ℤ) :=
  rate γ ε N * (n+1)^2 * root (Epoch.stages n u)

theorem service (t₀ : Axis T) (w : Axis W) (v : Axis (Axes T I))
    (q : Guide A α B y₀ D f P L n θ)
    (a : Flight.Fleet β ε γ) (m : v.len ≤ N) (k : (twice B).Legal (duration F u.toNat))
    (h₀ : 0 ≤ u) (h₁ : u ≤ θ) :
    let y := launch t₀ w v β B f y₀.chart.live F u
    let j := charge γ ε N v.len u
    Epoch.Finished P f.bank (· ∈ (univ : Finset (Axes T I))) (movers B y₀.chart F) 0 θ
      (boost f.tree y₀.chart.live u) L n u j y.value ∧ y.cost ≤ j := by
  obtain ⟨z,p⟩ := Epoch.travel_ok a m (q.condition.gate k h₀ h₁)
  obtain ⟨e,r⟩ := launch_ok t₀ w v β B f y₀.chart.live F u
  dsimp only
  rw [e]
  have v₀ : 350*(v.len+1) ≤ 350*(v.len+1)^2*root (Epoch.stages v.len u) := by
    apply le_trans _ (Nat.le_mul_of_pos_right _ (root_pos _))
    exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
  have g : charge γ ε N v.len u =
      Epoch.rate γ ε N * (v.len+1)^2 * root (Epoch.stages v.len u) +
        350*(v.len+1)^2 * root (Epoch.stages v.len u) := by unfold charge rate;ring
  refine ⟨?_,?_⟩
  · rw [←q.condition.mate]
    exact z.weaken (by rw [g];omega)
  apply le_trans r
  rw [←q.condition.mate,g]
  exact Nat.add_le_add ((Nat.le_add_right ..).trans p) v₀

end Ferry

end
end FastLDMI.Gliding
