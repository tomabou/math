import FastLDMI.Window.Ruler.Run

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

def attempt (t₀ : Axis T) (w : Axis W) (v : Axis (Axes T I))
    (β : MM.Bank) (B : Tree T W) (f : Tier.Install.Snapshot T I K)
    (t : Finset T) (F : Finset W) (k : ℕ) :=
  let a := Ferry.launch t₀ w v β B f t F (2*k)
  (⟨(a.value.1 / 2).toNat,a.cost+steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.mul,.read,.mul,.mul,.write]⟩ : Result ℕ)

def price (γ ε : ℝ) (N m : ℕ) := (Ferry.rate γ ε N + 20) * (m+1)^2

theorem charge_le (γ ε : ℝ) (N m k : ℕ) :
    Ferry.charge γ ε N m (2*(k:ℤ)) + 20 ≤
      price γ ε N m * root (min (2*k) (m+1)) := by
  have r : 1 ≤ (m+1)^2 * root (min (2*k) (m+1)) :=
    Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (root_pos _))
  unfold price Ferry.charge Epoch.stages
  rw [show (2*(k : ℤ)).toNat = 2*k by omega,Nat.add_mul,Nat.add_mul]
  rw [Nat.mul_assoc 20]
  omega

theorem attempt_ok (t₀ : Axis T) (w : Axis W) (v : Axis (Axes T I))
    (a : Flight.Fleet β ε γ) (h : v.len ≤ N)
    (q₀ : Guide A α B y₀ D f P L n θ) (b₀ : y₀.chart.stopped)
    (l₀ : B.Legal (duration F k)) (m₀ : (2:ℤ)*k ≤ θ) (e : 0 < k) :
    Trial B y₀.chart F k v.len (price γ ε N v.len)
      (attempt t₀ w v β B f y₀.chart.live F) := by
  refine ⟨e,?_⟩
  intro m p r
  have z : (twice B).Legal (duration F (2*(m:ℤ)).toNat) := by
    rw [show (2*(m:ℤ)).toNat = 2*m by omega,←double_duration]
    exact twice_legal (legal_le l₀ (duration_le r))
  obtain ⟨x,y⟩ := service t₀ w v q₀ a h z (by omega) (by omega)
  exact ⟨half q₀.valid b₀ (Ferry.endpoint q₀ z x) p,
    (Nat.add_le_add_right y 20).trans (charge_le ..)⟩

end Ruler

end
end FastLDMI.Gliding
