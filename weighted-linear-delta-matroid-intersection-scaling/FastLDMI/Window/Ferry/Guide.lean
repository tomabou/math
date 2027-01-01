import FastLDMI.Window.Ferry.Allow
import FastLDMI.Global.Split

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

structure Guide (A : Mat (Axes T I) K) (α : I → ℤ) (B : Tree T W)
    (y : Face T I K) (D : MatrixD (Axes T I) W) (f : Tier.Install.Snapshot T I K)
    (P : Book (Axes T I) K) (L : Polar.Change (Axes T I) K) (n : ℕ) (θ : ℤ) : Prop where
  condition : Condition P f.bank (twice B) y.chart.live D f.tree L n 0 θ
  valid : Numeric.Valid A α B y
  actual : Actual A α y f
  before : Tier.Seat A f.saved y.chart.live y.chart.price (Tier.weight α y.marks) P f.tree.toBed L

theorem guide (a : Numeric.Valid A α B y₀) (b : Actual A α y₀ f)
    (g : Grid (twice B) y₀.chart.live D)
    (p : Placed (sites (twice B) D) (fare (twice B)) f.tree.toBed)
    (n₀ : Tier.Normal n f.bank All f.tree) (h : Tier.Clear f.bank All f.tree θ) :
    ∃ P L, Guide A α B y₀ D f P L n θ := by
  obtain ⟨P,L,e,w⟩ := b.forest
  refine ⟨P,L,⟨?_,twice_shape a.shape,g,?_,w,p,n₀,h⟩,a,b,e⟩
  · exact congrArg Input.mate e.input
  intro i z
  have m : f.tree.q (inl i) = -(2*y₀.chart.price i) := e.price i z
  omega

variable (q : Guide A α B y₀ D f P L n θ)
    (p : Trip P f.bank R (movers B y₀.chart F) 0 θ (boost f.tree y₀.chart.live u) L l y M X)
    (v : l ≤ u)
include q p v

theorem live_price (i : T) (e : i ∈ y₀.chart.live) :
    y.q (inl i) = if B.pos i ∈ F then f.tree.q (inl i) - l else f.tree.q (inl i) := by
  have a := q.condition.entry F (p.nonneg.trans v)
  rw [singles p a.active.single (by rw [q.condition.mate];rfl),same_active _ _ e]
  simp [movers,moving,e]

theorem signal :
    Tier.Signal A α B y₀ f.saved P f.tree.toBed L y.toBed M
      (moving B y₀.chart.live F) (fun _ => l) := by
  have a := q.condition.entry F (p.nonneg.trans v)
  obtain ⟨q₀,w⟩ := total p
  refine ⟨q.before,q.valid,q.actual.projects,⟨(p.beginAt a).cache.toSheet,?_⟩,filter_subset ..,?_⟩
  · rw [q₀]
    exact q.before.orient.relabel w
  intro i z
  obtain ⟨i₀,i₁⟩ := mem_filter.mp z
  rw [live_price q p v i i₀,if_pos i₁];ring

theorem safe (s : v₀ ∈ F) (e : B.AtGap y₀.chart v₀ g) : l ≤ g := by
  obtain ⟨i,j,d,ne,v₁,v₂,z,rfl⟩ := e
  obtain ⟨J,w,b⟩ := q.before.numerical q.valid q.actual.projects z
  have h := (signal q p v).current.lower (q.before.singles _) w
  rw [term_fee,sum_pair ne] at h b
  rw [live_price q p v i (z.1 (by simp)),live_price q p v j (z.1 (by simp)),v₁,v₂,if_pos s,if_pos s] at h
  omega

theorem early (k : (twice B).Legal (duration F u.toNat)) (w : l < u)
    (a : ¬ Stopped y.m (tight y.q y.B) (movers B y₀.chart F)) :
    ∃ v ∈ F, B.AtGap y₀.chart v l := by
  have loc := q.condition.localize (F:=F) k p w
  by_contra! h
  exact a (((signal q p v).stopped (D:=F) ⟨loc.placed,loc.pos,loc.separate⟩
    (fun _ => mem_filter)).mpr h)

end Ferry

end
end FastLDMI.Gliding
