import GMP.Panels.RimTrace
import GMP.Refresh.Board

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}

namespace Bag

variable {h} (B : h.Bag)


theorem probe_with_solution (run : Change.Lineage G.matrix s t h.code)
    (l : B.Unused c₁) (r : B.Unused c₂) (sol : B.Solves c₂ C) :
    B.table c₁ c₂ = h.plate c₁ c₂ +
      ∑ v : B.Rim, B.scale C c₂ v * h.plate c₁ (B.endpoint v) := by
  apply B.reg.probe B.endpoint (B.scale C c₂) B.represented
  intro i visible
  rcases B.visible_end l i visible with ⟨v,e⟩|⟨g,j,gt,le,e⟩
  · rw [e]
    exact B.equation run sol r v
  rw [e,B.private_miss r gt le]
  exact (sum_eq_zero fun v _ => mul_eq_zero_of_right _ (B.private_quiet gt le v)).symm

/-- Residual probe identity on the actual frozen chart. Both sides use
the same committed sheet. The update involves only the original
basis contact restricted to the spent real and source positions. -/
theorem probe (run : Change.Lineage G.matrix s t h.code) (l : B.Unused c₁)
    (r : B.Unused c₂) (tie : h.age c₁ + h.age c₂ = 2*k+1) :
    B.table c₁ c₂ = h.plate c₁ c₂ +
      ∑ i : ↥B.U, ∑ j : ↥B.U, B.vector c₁ i * B.K⁻¹ i j * B.vector c₂ j := by
  obtain ⟨C,sol⟩ := B.solution c₂
  rw [B.probe_with_solution run l r sol,← B.port_charge run sol l tie,
    B.charge_K run B.regular_K l r sol]


end Bag
end GMP.Panels.FrozenChart

