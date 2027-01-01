import FastLDMI.Window.Convoy.Commit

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

/-- Packets are computed before any in-place update of the ambient table. -/
def book (w₀ : Axis W) (v₀ : Axis (Axes T I)) (β : MM.Bank)
    (B : Tree T W) (D : MatrixD (Axes T I) W) (x : Store (Axes T I) K)
    (t : Finset T) (F : Finset W) (σ : W → ℕ) :=
  Cells.tab w₀ (Cells.ifHere F (fun i => ask w₀ v₀ β B D x t i (σ i)) none)

def AllJobs (B : Tree T W) (D : MatrixD (Axes T I) W) (S : Chart T I K)
    (F : Finset W) (σ : W → ℕ)
    (x : Store (Axes T I) K) (X : Matrix (Axes T I) (Axes T I) K)
    (n : ℕ) (v : Axis (Axes T I)) (jobs : W → Option (Ship.Packet (Axes T I) K))
    (γ ε : ℝ) (N m : ℕ) :=
  ∀ i ∈ F, ∃ p, jobs i = some p ∧ Accepted B D S i x X n (σ i) v p
    (Tiles.allowance γ ε N m (Distance.size B D i))

theorem book_ok (a : Flight.Fleet β ε γ) (p : w₀.len ≤ 2*N) (m : v₀.len+1 ≤ N)
    (q₀ : Start B D y₀.chart x X n) (all : ∀ e, e ∈ order)
    (s : N ≤ data.M^2) (z : Numeric.Query data B y₀ F true none)
    (width : B.Width y₀.chart F true (B.limit none order) σ) :
    let t := book w₀ v₀ β B D x y₀.chart.live F σ
    AllJobs B D y₀.chart F σ x X n v₀ t.value γ ε N data.M ∧
    t.cost ≤ 4+10*w₀.len+∑ i ∈ F, tariff γ ε N (Distance.size B D i) := by
  have u (i : W) (j : i ∈ F) := ask_ok a p m q₀ ((Ruler.independent z).2.1 j)
    (nonempty q₀ z j rfl) (Ship.legal all z j (width.bound i j))
  dsimp only [book]
  refine ⟨?_,?_⟩
  · intro i j
    rw [Cells.tab_at,Cells.ifHere_eq _ _ _ _ j]
    obtain ⟨o,k,b,t⟩ := u i j
    exact ⟨_,k,accept b (width.safe i j) m s (nonempty q₀ z j rfl)⟩
  rw [Cells.tab_if]
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro i j
  obtain ⟨_,_,_,t⟩ := u i j
  exact le_trans (Nat.le_add_right _ _) t

end Convoy

end
end FastLDMI.Gliding
