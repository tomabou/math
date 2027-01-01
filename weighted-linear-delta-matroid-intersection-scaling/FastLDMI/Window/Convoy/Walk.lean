import FastLDMI.Window.Convoy.Transfer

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

/-- The ambient table may already have been changed on previously committed
sectors. This certificate permits arbitrary current alternating input. -/
structure Accepted (B : Tree T W) (D : MatrixD (Axes T I) W) (S : Chart T I K)
    (w : W) (x : Store (Axes T I) K) (X : Matrix (Axes T I) (Axes T I) K)
    (n r : ℕ) (v : Axis (Axes T I)) (o : Packet (Axes T I) K) (b : ℕ) : Prop where
  ok : ∀ z : Store (Axes T I) K, Alt z.B → ∃ Y X₁, Relief B D S w x X n (2*(r:ℤ)) Y X₁ ∧
    Welded (· ∈ reach B D w) z Y (Tiles.attach v o z).value X₁ ∧
    (Tiles.attach v o z).cost + 100 ≤ b

theorem accept (a : Permit B D S w x X n r γ ε N o)
    (u : ∀ g, B.AtGap S w g → 2*(r:ℤ) ≤ g)
    (t : v₀.len+1 ≤ N) (k : N ≤ m^2) (d : (reach B D w).Nonempty) :
    Accepted B D S w x X n r v₀ o (Tiles.allowance γ ε N m (Distance.size B D w)) := by
  constructor
  intro z s
  have j := Ruler.early a.solved.endpoint (fun i h => mem_singleton.mp h ▸ u)
  obtain ⟨A₀,h,f,l⟩ := a.solved.action
  have p := a.box.1
  have e := room a.box t
  rw [Boxes.Box.ax,Boxes.length] at e f
  have h₁ := h.applied
  obtain ⟨w₀,g,c⟩ := Tiles.attach_ok a.area a.box l f s t e d h₁.localView
  refine ⟨_,_,⟨⟨h₁.supported,h₁.unit,w₀⟩,?_,?_⟩,g,?_⟩
  · rw [←j];exact ⟨h.trajectory.fixed,h.trajectory.price,h.trajectory.pull⟩
  · rw [←j];exact h.price
  rw [p] at c e
  exact le_trans (Nat.add_le_add_right c _) (Tiles.bill e t k (card_pos.mpr d))

end Convoy

end
end FastLDMI.Gliding
