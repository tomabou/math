import FastLDMI.Window.Convoy.Sequence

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

theorem bills (q₀ : Start B D S x X n) (k : F ⊆ B.verts)
    (p : w₀.len ≤ 2*N) (a : v₀.len+1 ≤ N) (s : N ≤ m^2) :
    (∑ i ∈ F, tariff γ ε N (Distance.size B D i)) +
      (∑ i ∈ F, Tiles.allowance γ ε N m (Distance.size B D i)) ≤
    Ship.unit γ ε N m * (4*N) := by
  have h := Nat.mul_le_mul_left (Ship.unit γ ε N m) (Ship.total a p q₀ k)
  refine le_trans ?_ h
  rw [←sum_add_distrib,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  have u : Distance.size B D i + 1 ≤ N := by
    rw [v₀.length_eq] at a
    exact le_trans (Nat.succ_le_succ (card_le_univ _)) a
  exact le_trans (Nat.add_le_add_right (Nat.le_add_right _ 100) _) (Tiles.unit u s)

theorem fees {b y z : ℕ} (q₀ : Start B D S x X n) (k : F ⊆ B.verts)
    (p : w₀.len ≤ 2*N) (a : v₀.len+1 ≤ N) (s : N ≤ m^2)
    (h : b ≤ 4+10*w₀.len+∑ i ∈ F, tariff γ ε N (Distance.size B D i))
    (u : y ≤ 3+20*w₀.indices.length+∑ i ∈ F, Tiles.allowance γ ε N m (Distance.size B D i))
    (c : z ≤ 2000*N^2) (e : Ship.rate γ ε N ≤ κ) :
    1+(b+y+z+100) ≤ κ*N*m*N := by
  have l := bills (γ:=γ) (ε:=ε) q₀ k p a s
  have v := Ship.covered e (by omega : 0 < N) s
  have i := Nat.le_self_pow (by decide : 2 ≠ 0) N
  have d : w₀.indices.length = w₀.len := rfl
  omega

theorem finish (w₀ : Axis W) (v₀ : Axis (Axes T I)) (seed : T)
    (q₀ : Start B D y₀.chart x X (Global.limitRows m y₀.chart.live I))
    (legal : B.Legal σ) (width : B.Width y₀.chart F true q σ)
    (h : Current B D y₀.chart F F σ x y X X₀ (Global.limitRows m y₀.chart.live I) m) :
    Global.Plain m (B.shorten σ) (Global.Sweep.doubled w₀ v₀ B seed σ D).val
      (y₀.raise (B.prices σ)) y := by
  have j : Ahead B y₀.chart y.q (double σ) := by rw [←end_paid width];exact h.live
  refine ⟨Ruler.refreshed w₀ v₀ seed q₀.valid.shape legal q₀.grid ?_,
    ⟨⟨_,h.ready.forest⟩,j.matched rfl⟩,h.ready.normal⟩
  have u₀ := q₀.grid.projected (twice_shape q₀.valid.shape) (twice_legal legal)
  have u₁ := h.placed
  unfold Positioned at u₁
  rw [end_paid width,twice_shorten] at u₁
  rw [twice_shorten] at u₀
  exact ⟨u₀,u₁⟩

end Convoy

end
end FastLDMI.Gliding
