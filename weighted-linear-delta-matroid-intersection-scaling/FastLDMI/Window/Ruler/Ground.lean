import FastLDMI.Window.Ruler.Share
import FastLDMI.Global.Grid.Doubled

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

theorem relabel (a : Global.Ground B D y₀ x) (s : B.Shape)
    (e : ∀ i j, j ∈ B.verts → E i j = D i j) : Global.Ground B E y₀ x := by
  have b : sites (twice B) E = sites (twice B) D := funext fun i => same_iff.mpr (e i)
  refine ⟨⟨fun i => ⟨?_,?_⟩,?_⟩,?_⟩
  · intro v h w k; rw [e _ _ h,e _ _ k]; exact (a.grid.label i).upper h k
  · intro v h w k; rw [e _ _ h,e _ _ k]; exact (a.grid.label i).lower h k
  · intro i h; change E (inl i) (B.pos i) = 0;rw [e _ _ (s.placed i)];exact a.grid.live _ h
  change Placed (sites (twice B) E) _ _
  rw [b]
  exact a.located

theorem refreshed (w : Axis W) (v : Axis (Axes T I)) (seed : T)
    (p : B.Shape) (h : B.Legal σ) (g : Grid (twice B) t D)
    (e : Global.Ground (B.shorten σ) (Distance.shift (twice B) (double σ) D) y₀ x) :
    Global.Ground (B.shorten σ) (Global.Sweep.doubled w v B seed σ D).val y₀ x :=
  relabel e (p.shorten _) (Global.Sweep.doubled_ok w v seed σ D p h g.label)

theorem low_price (d : ℕ) {l n a g k : ℕ} (p : n+1 ≤ N) (h : l ≤ 2*N)
    (s : a ≤ 4+12*l) (r : g ≤ Ferry.charge γ ε N n (2*(d : ℤ)))
    (f : k ≤ 2000*N^2) :
    1+(a+g+k+100) ≤ rate γ ε N * N^2 * root d := by
  have q : root (Epoch.stages n (2*(d:ℤ))) ≤ 2*root d := by
    apply root_limit
    unfold Epoch.stages;omega
  have j : g ≤ Ferry.rate γ ε N * N^2 * (2*root d) := by
    apply r.trans
    unfold Ferry.charge
    gcongr
  have j₀ : N ≤ N^2 := Nat.le_self_pow (by decide) _
  have j₁ : 1 ≤ N^2 := by omega
  have j₂ : N^2 ≤ N^2 * root d := Nat.le_mul_of_pos_right _ (root_pos d)
  unfold rate
  ring_nf at j ⊢
  omega

def raiseAll (w : Axis W) (t₀ : Axis T) (v : Axis (Axes T I))
    (seed : T) (β : MM.Bank) (x : Global.Scene T I K W × (W → ℕ)) :=
  let c := x.1
  let f := first c.chosen x.2 w.indices
  let z := Ferry.launch t₀ w v β c.tree c.live.snap c.live.active c.chosen (2*f.value)
  let p := Global.Sweep.doubled w v c.tree seed x.2 c.grid
  (⟨(z.value.2.1,p.val),f.cost+z.cost+p.time+
    steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.mul,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.write,.write]⟩ : Result (Global.Moved T I K W))

def low (w : Axis W) (t₀ : Axis T) (v : Axis (Axes T I)) (seed : T) (β : MM.Bank) (_ : Zone) :
    Scaling.Task (Global.Scene T I K W × (W → ℕ)) (Global.Moved T I K W) :=
  Stations.task fun x => Pulse.invoke (raiseAll w t₀ v seed β x)

theorem low_det (w : Axis W) (t₀ : Axis T) (v : Axis (Axes T I))
    (seed : T) (β : MM.Bank) (z : Zone) :
    Scaling.Task.Deterministic (low (K:=K) w t₀ v seed β z) :=
  Stations.deterministic _

end Ruler

end
end FastLDMI.Gliding
