import GMP.Panels.RimTest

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


theorem index_of_single (single : B.region v = {B.indexAt v})
    (mx : x ∈ B.region v) (level : h.level x = h.age c₁) (C : SignalSpace n m) :
    C x = B.scale C c₁ v * B.portRow v x := by
  obtain rfl : x = B.indexAt v := mem_singleton.mp (single ▸ mx)
  rw [scale,ite_eq_left ((B.index_age v).symm.trans level),B.index_one,mul_one]

theorem index_of (sol : B.Solves c₁ C) (mx : x ∈ B.region v)
    (level : h.level x = h.age c₁) :
    C x = B.scale C c₁ v * B.portRow v x := by
  rcases v with u|⟨J|p,l⟩|z
  · exact B.index_of_single rfl mx level C
  · rw [scale,B.rim_busy]
    split
    · exact B.leading sol (B.positive l) mx level
    next off =>
      rw [zero_mul]
      by_contra nz
      exact off (B.leading_active sol (B.positive l) mx level nz)
  · exact B.index_of_single rfl mx level C
  · exact B.index_of_single rfl mx level C

theorem combined (sol : B.Solves c₁ C) (level : h.level x = h.age c₁)
    (active : x ∈ h.activeSpace B.spent B.proposal) :
    C x = ∑ v : B.Rim, B.scale C c₁ v * B.portRow v x := by
  obtain ⟨v,mv⟩ := (h.scope_full B.sub x).mp active
  rw [sum_eq_single v]
  · exact B.index_of sol mv level
  · intro w _ diff
    apply mul_eq_zero_of_right
    by_contra nz
    exact diff (h.scope_unique (h.row_support nz) mv)
  simp

theorem scale_level (nz : B.scale C c₁ v ≠ 0) : B.gauge v = h.age c₁ := by
  unfold scale at nz
  split at nz
  · assumption
  contradiction


end Bag
end GMP.Panels.FrozenChart

