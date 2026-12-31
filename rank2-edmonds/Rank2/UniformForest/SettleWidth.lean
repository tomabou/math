import Rank2.UniformForest.BenchRestore
import Rank2.UniformForest.MainPair
import Rank2.OnlinePost.Basics
set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
open Epoch
variable {f : Rates} {j : Design m n p} {X : Assets f d m p} {s : Lane m p}
    {r₀ : Registers A s d n} {M : Meso.Delay.Handler m n p s.delay}

open Queue UniformDense
open scoped Classical


open OnlineRename Link
variable {e : Departure s} {D : Swing e} {H : Draft.Shape e.flight.ledger}


open OnlineSchedule OnlineAssets
namespace Handover
variable {B₀ : Berth m p} {q u : Thin.Choice (Fin p)} {l : Thin.Choice (Line m)}
    {g : Curtain D.Z (Swing.pivot s l)}

open Swing 
universe u₀
variable {ι : Type u₀} {α : Type 1} {V : ι → Wire} {z : α → ι}
    {R : Flow A V} {N : ℕ}


open Space
variable {r : Link A e d n} {w : Code A (Expansion.Columns m p)}
    {i : Code A (Supply e q u)} {y : Code A (Extended s.I (Line m) l)}
    {k : Code A (Cup.Pair n D.Z (pivot s l))} {o : Code A g.wire}


open OnlineStrips
variable {F : Guard Rates} {J : Guard (Design m n p)}
set_option maxHeartbeats 860000
set_option maxRecDepth 15000


namespace Settle
variable {h₀ : s.delay+e.size ≤ J.spec.block}


/-- The width-sensitive fixed multiplier and the small fees of a
single passage between positions. -/
abbrev argument (t : ℕ) := 16*t+1024
abbrev start (c t : ℕ) := 64*c+1024*t+1048576
abbrev adjusted (c t m : ℕ) := start c t + 2*levels m
abbrev minimum (c t m : ℕ) := 1048576*(limit (m+1)+c+t+1)
abbrev price (m t : ℕ) := 1048576000*(m+1)*(limit (m+1))^3 + 1048576*(t+1)

theorem twice (x : ℕ) : limit (2*x) ≤ limit x+1 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [limit,limit,Nat.mul_comm 2 x,Nat.log_mul_base Nat.one_lt_two hx]

theorem wide (m : ℕ) : limit (32*m) ≤ limit (m+1)+5 := by
  have h₁ := twice m
  have h₂ := twice (2*m)
  have h₃ := twice (4*m)
  have h₄ := twice (8*m)
  have h₅ := twice (16*m)
  have h : limit m ≤ limit (m+1) := limit_mono (Nat.le_succ m)
  rw [Nat.add_comm m 1]
  ring_nf at h₂ h₃ h₄ h₅ h₁ ⊢
  rw [Nat.add_comm 1 m]
  omega

theorem small (m : ℕ) : levels m+1 = limit (m+1) := by
  unfold levels limit width
  rw [Nat.add_comm 1 m]

theorem adequate (h : minimum c t m ≤ N) :
    fuel m (adjusted c t m) ≤ N := by
  have ha : 2 ≤ limit (m+1) := by unfold limit;omega
  have hw := wide m
  have hs := small m
  unfold fuel adjusted start
  unfold minimum at h
  omega

abbrev proceedCost (m t : ℕ) :=
  (1+Main.stretchW m+2+budget m (1+argument t+1) t+1) + allot m+1

abbrev localPrice (m t : ℕ) :=
  OnlineMeter.allowance m+1+
    (proceedCost m t + (2*argument t+(argument t+6+t+1)+argument t+5+1))+1+
      Saved.groupedW m+1

end Settle

end Handover
end Rank2.UniformForest.Interior
