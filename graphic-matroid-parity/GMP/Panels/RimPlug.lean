import GMP.Panels.RimPrivate
import GMP.Panels.RimJoin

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

variable {v w : B.Rim}


theorem plate_port (unused : B.Unused c₁) (tie : h.age c₁ + B.gauge v = 2*k+1) :
    ∑ x, B.portRow v x * B.load c₁ x = h.plate c₁ (B.endpoint v) := by
  cases unused with
  | source _ _ => exact B.now_port rfl tie
  | enter g j issued _ =>
    by_cases late : 1 < j
    · rcases g with J|p
      · exact B.future_port issued late v
      exact (not_le.mpr late (show j ≤ 1 from issued.2.2)).elim
    have eq : j = 1 := le_antisymm (not_lt.mp late) issued.2.1
    subst j
    exact B.now_port rfl tie
  | leave _ _ _ => exact B.now_port rfl tie

theorem port_charge (run : Change.Lineage G.matrix s t h.code) (sol : B.Solves c₁ C)
    (unused : B.Unused c₂) (tie : h.age c₂ + h.age c₁ = 2*k+1) :
    ∑ x, C x * B.load c₂ x =
      ∑ v : B.Rim, B.scale C c₁ v * h.plate c₂ (B.endpoint v) := by
  rw [B.sum_leading run sol tie]
  apply sum_congr rfl
  intro v _
  by_cases e : B.scale C c₁ v = 0
  · simp [e]
  rw [B.plate_port unused (by rw [B.scale_level e,tie])]


end Bag
end GMP.Panels.FrozenChart

