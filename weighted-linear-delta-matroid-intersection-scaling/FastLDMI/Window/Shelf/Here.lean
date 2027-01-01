import FastLDMI.Window.Dock.View

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Shelf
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

structure Start (B : Numeric.Tree T W) (D : MatrixD (Axes T I) W) (S : Chart T I K)
    (x : Store (Axes T I) K) (X : Matrix (Axes T I) (Axes T I) K) (n : ℕ) : Prop where
  valid : B.Ready S.live
  alt : Alt S.mat
  price : Matched S x.q
  grid : Grid (twice B) S.live D
  placed : Placed (sites (twice B) D) (fare (twice B)) x.toBed
  forest : Recode.Ready (plant S) All n x X

structure Here (B : Numeric.Tree T W) (D : MatrixD (Axes T I) W) (S : Chart T I K)
    (w : W) (e : U → Axes T I) (g : Axes T I → U) (s : Finset U) : Prop where
  loc : w ∈ B.verts
  sector : Recode.Zone (· ∈ reach B D w) e g
  live : ∀ i, i ∈ s ↔ e i ∈ movers B S {w}

variable (q₀ : Start B D S x X n)
include q₀

theorem here (h : i ∈ S.live) (k : B.pos i = w) :
    (inl i : Axes T I) ∈ reach B D w := by
  subst w
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro e h₀
  have b₀ := q₀.grid.live _ h
  change D (inl i) (B.pos i) = 0 at b₀
  have t₀ := q₀.valid.pos _ ((B.mem_incident _ _).mp h₀).1
  omega

theorem only (loc : w ∈ B.verts) (h : i ∈ S.live)
    (k : (inl i : Axes T I) ∈ reach B D w) : B.pos i = w := by
  by_contra y
  obtain ⟨j,⟨z,r,t⟩,_⟩ := q₀.valid.shape.route _ loc _ (q₀.valid.shape.placed i) (Ne.symm y)
  have b := (mem_filter.mp k).2 _ ((B.mem_incident _ _).mpr ⟨z,r⟩)
  have m := (q₀.grid.label (inl i)).from ((twice_shape q₀.valid.shape).placed i)
    (q₀.grid.live _ h) loc
  rw [twice_metric] at m
  change D (inl i) w = 2*B.metric (B.pos i) w at m
  rw [Tree.metric,←sum_erase_add _ _ z,if_pos (show B.split j (B.pos i) w from Ne.symm t)] at m
  omega

theorem sealed (v : w ∈ B.verts) : Sealed (· ∈ reach B D w) x := by
  intro i
  have h := same_iff.mp (q₀.placed.fixed i) w v
  simp only [reach,mem_filter,Near,h,mem_univ]

theorem whole (v : w ∈ B.verts) (i : Axes T I) (h : i ∈ reach B D w) :
    (plant S).mate i ∈ reach B D w :=
  (q₀.forest.trim (sealed q₀ v)).forest.mate h

end Shelf

end
end FastLDMI.Gliding
