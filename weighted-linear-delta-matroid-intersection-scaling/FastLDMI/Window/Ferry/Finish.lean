import FastLDMI.Window.Ferry.Guide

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

/-- Elapsed time measured in doubled units of price. -/
structure Endpoint (B : Tree T W) (S : Chart T I K) (F : Finset W) (u l : ℤ) : Prop where
  nonneg : 0 ≤ l
  bound : l ≤ u
  safe : ∀ v ∈ F, ∀ g, B.AtGap S v g → l ≤ g
  event : l < u → ∃ v ∈ F, B.AtGap S v l

structure Landing (A : Mat (Axes T I) K) (α : I → ℤ) (B : Tree T W)
    (y₀ : Face T I K) (D : MatrixD (Axes T I) W) (f : Tier.Install.Snapshot T I K)
    (n : ℕ) (σ : W → ℕ) (y : Store (Axes T I) K) : Prop where
  ground : Global.Ground (B.shorten σ) (Distance.shift (twice B) (double σ) D)
    (y₀.raise (B.prices σ)) y
  normal : Tier.Normal n f.bank All y
  certified : Tier.Rewrite.Certified A f.saved y₀.chart.live (y₀.raise (B.prices σ)).chart.price
    (Tier.weight α y₀.marks) f.bank y
  ordinary : Tier.Panel.Clean f → Tier.Panel.Ordinary (y₀.raise (B.prices σ)) y

theorem endpoint (q : Guide A α B y₀ D f P L n θ)
    (k : (twice B).Legal (duration F u.toNat))
    (a : Epoch.Finished P f.bank R (movers B y₀.chart F) 0 θ (boost f.tree y₀.chart.live u)
      L n u κ out) : Endpoint B y₀.chart F u out.1 := by
  obtain ⟨M,X,p,_⟩ := a.history
  refine ⟨p.nonneg,a.bound,fun _ h _ => safe q p a.bound h,?_⟩
  intro v
  obtain ⟨z,N,Z,r,w⟩ := a.arrived.resolve_left v.ne
  exact early q r a.bound k v w

theorem arrive (q : Guide A α B y₀ D f P L n θ)
    (k : (twice B).Legal (duration F u.toNat))
    (p : Trip P f.bank R (movers B y₀.chart F) 0 θ (boost f.tree y₀.chart.live u) L l y M X)
    (v : l ≤ u) (a : Tier.Normal n f.bank All y)
    (w : l = 2*(d : ℤ)) :
    Landing A α B y₀ D f n (duration F d) y := by
  have z : duration F l.toNat = double (duration F d) := by
    rw [double_duration,show l.toNat = 2*d by omega]
  have h := q.condition.grid.projected q.condition.shape
    (legal_le k (duration_le (show l.toNat ≤ u.toNat by omega)))
  have h₁ := (q.condition.follow (F:=F) p v k).1
  unfold Mobile at h₁
  rw [z,twice_shorten] at h h₁
  have e := (p.beginAt (q.condition.entry F (p.nonneg.trans v))).cache
  have e₁ : ∀ i ∈ y₀.chart.live,
      y.q (inl i) = -(2*(y₀.raise (B.prices (duration F d))).chart.price i) := by
    intro i n
    have b : f.tree.q (inl i) = -(2*y₀.chart.price i) := q.before.price i n
    rw [live_price q p v i n,b]
    change _ = -(2*(y₀.chart.price i + duration F d (B.pos i)))
    unfold duration
    split <;> omega
  have s := (signal q p v).finish e₁
  refine ⟨⟨h,h₁⟩,a,⟨_,_,s,e⟩,?_⟩
  intro b
  have z₁ : Pivot A (Tier.target y₀.chart.live f.saved) y₀.chart.mat := by
    rw [Tier.target,←q.actual.origin b]
    exact q.actual.exact.2
  have z₂ : y₀.chart.Signed (Tier.weight α y₀.marks) f.saved.saved := by
    rw [←q.actual.origin b]
    exact q.valid.signs
  have z₃ := Tier.end_tail (S:=(y₀.raise (B.prices (duration F d))).chart)
    s e b q.actual.exact.1 z₂ z₁ q.valid.origin.1
  exact ⟨⟨_,z₃.1⟩,z₃.2⟩

end Ferry

end
end FastLDMI.Gliding
