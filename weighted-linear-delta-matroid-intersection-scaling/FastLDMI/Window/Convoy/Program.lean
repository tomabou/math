import FastLDMI.Window.Convoy.Advance
import FastLDMI.Global.Join.Providers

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

def price (γ ε : ℝ) (N : ℕ) := 320 + Ship.rate γ ε N + Ruler.rate γ ε N

theorem profile (q : Global.Arithmetic ε) : Global.Series (price q.menu ε) ε := by
  have y : Global.Series (Epoch.rate q.menu ε) ε := by
    refine (q.weak_ok.factor 30).mono ?_
    intro n _
    unfold Epoch.rate Arithmetic.weak Weak.fare Flight.rate
    omega
  have z : Global.Series (Ship.rate q.menu ε) ε := (y.constant 1).factor 20000000
  have r : Global.Series (Ruler.rate q.menu ε) ε :=
    (((y.constant 350).constant 20).factor 10000).right (Series.logarithm.constant 2)
  exact (z.initial 320).together r

theorem dimensions (h : Global.Geometry a₀ b₀ M U l₀) :
    Ruler.Dimensions (ordinal a₀) (ordinal b₀) (ordinal (width a₀ b₀))
      (Global.both a₀ b₀) M := by
  have p := h.size.large
  exact ⟨by rw [ordinal_len];exact h.capacity,by rw [ordinal_len];exact h.pairs,
    by rw [ordinal_len];exact h.terms,by omega⟩

def program : Global.LowerFamily := fun g K _ _ m i N u data h =>
  let w := ordinal m
  let k := ordinal i
  let t := ordinal (width m i)
  let v := Global.both m i
  let seed := Global.terminal h.vertex_pos i
  ⟨Stations.sizes w v t data.M,Ruler.task w k t v g.menu,Ship.individual w v g.menu,
    Ruler.low w t v seed g.menu,(Global.unitMotion (K:=K) g h).task,
    advance w v seed g.menu⟩

end Convoy

end
end FastLDMI.Gliding
