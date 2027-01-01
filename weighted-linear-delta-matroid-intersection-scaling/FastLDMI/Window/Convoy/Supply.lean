import FastLDMI.Window.Convoy.Program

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

open Global Tier.Emit Numeric.Entry.Code
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] {q : Global.Arithmetic ε}
  {a₀ b₀ M U : ℕ} {l₀ : Global.Label a₀ b₀}

/-- Certified deterministic common and individual width computations, and their
corresponding physical price movements, with a single uniform cost profile. -/
theorem valid : Global.LowerFamily.Valid program := by
  intro ε q
  refine ⟨price q.menu ε,profile q,?_⟩
  intro K _ _ m i N u data h
  have d := dimensions h
  have r : 320 ≤ price q.menu ε N := by unfold price;omega
  have r₀ : Ship.rate q.menu ε N ≤ price q.menu ε N := by unfold price;omega
  have r₁ : Ruler.rate q.menu ε N ≤ price q.menu ε N := by unfold price;omega
  have b := h.size.cover
  have l := d.len
  have w : ∀ e, e ∈ List.finRange m := by simp
  let seed := Global.terminal h.vertex_pos i
  refine ⟨⟨Stations.sizes_det _ _ _ _,Ruler.deterministic _ _ _ _ _,
      Ship.individual_det _ _ _,?_,?_,?_⟩,
    ⟨Ruler.low_det _ _ _ _ _,advance_det _ _ _ _,?_,?_⟩⟩
  · exact fun t g => Stations.sizes_ok d.sites (by omega) d.terms (by omega) b r t g
  · exact fun h g c z => Ruler.task_ok q.fleet d b w h g c z u r₁
  · exact fun h g c z p e => Ship.individual_ok q.fleet d.sites l b r₀ w h g c z p e
  · exact fun h g c z a => Ruler.low_ok q.fleet seed d b w h g c z a u r₁
  · exact fun h g c z p e a => advance_ok q.fleet d.sites l seed b r₀ w h g c z p e a

end Convoy

end
end FastLDMI.Gliding
