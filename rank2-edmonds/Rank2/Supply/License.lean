import Rank2.Supply.Rates

/-! Verify every hypothesis of the charged improvement program. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Improve
open Polynomial History
variable {d n p m k w h q b t E j : ℕ} {δ ε : ℝ}

variable {c : Pack} {a : Gear d m k} {l : ℕ}


theorem Available.round (ha : Available c a δ w) (b : ℕ) :
    Round.Licensed a.cycle.pass (c.r₁ d m k w b) := by
  refine ⟨⟨c.query,ha.read,?_⟩,⟨c.G,c.point,c.align,ha.solve,?_⟩,
    ⟨c.labels,ha.label,?_⟩,?_,?_,?_⟩
  · exact (c.readH_fits d (k^2) b).trans (Nat.le_add_right ..)
  · dsimp only [Pack.r₁,Pack.roundH];omega
  · dsimp only [Pack.r₁,Pack.roundH];omega
  · exact Nat.le_add_left ..
  · dsimp only [Pack.r₁,Pack.roundH];omega
  · dsimp only [Pack.r₁,Pack.roundH];omega

theorem Available.loop (ha : Available c a δ w) (hh : 2 ≤ h) :
    Cycle.Licensed a.cycle (c.r₂ δ d m k w h) := by
  refine ⟨ha.pos,ha.round _,⟨c.ledger,ha.update,Nat.le_add_left ..⟩,?_,
    Nat.le_add_right ..,Nat.le_add_right ..,Nat.le_add_left ..,?_,?_,?_⟩
  · dsimp only [Pack.r₂,Pack.input,Keys.bump];omega
  · dsimp only [Pack.r₂,Pack.r₁,Pack.loopH];omega
  · dsimp only [Pack.r₂,Pack.loopH];omega
  · exact Nat.le_add_left ..

theorem Available.licensed (ha : Available c a δ w) (hh : 2 ≤ h) :
    Licensed a h (c.rates δ d m k w h) :=
  ⟨hh,ha.loop hh,Nat.le_add_right ..,⟨c.labels,ha.label,le_rfl⟩,
    ⟨c.query,ha.finalRead,c.readH_fits ..⟩,⟨c.G,c.point,c.align,ha.finalSolve,Nat.le_add_left ..⟩⟩

def Pack.cost (c : Pack) (δ : ℝ) (m n p k w : ℕ) :=
  work m n p k (c.rates δ 0 m k w 0)

theorem Pack.cost_eq (c : Pack) (δ : ℝ) (d m n p k w h : ℕ) :
    work m n p k (c.rates δ d m k w h) = c.cost δ m n p k w := rfl

end Rank2.Local.Improve

