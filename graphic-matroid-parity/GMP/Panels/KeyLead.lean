import GMP.Panels.KeyUpper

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


theorem leading (sol : B.Solves c₁ C) (busy : 0 < B.count (.inl J))
    (mx : x ∈ h.zone J.val B.proposal) (level : h.level x = h.age c₁) :
    C x = C (B.anchor J busy) * h.projected J.val B.proposal x := by
  have eq : B.defect J busy C x = 0 := by
    by_contra nz
    exact level.not_lt (B.lower_defect sol busy nz)
  rw [defect,interiorPart,ite_eq_left mx,sub_eq_zero] at eq
  rw [eq,projected]
  split
  · rfl
  next off =>
    rw [mul_zero]
    by_contra nz
    have le := B.solution_level sol (left_ne_zero_of_mul nz)
    rw [B.anchor_level,B.height_target] at le
    exact off (le_antisymm (h.bound (h.peak J).1 (right_ne_zero_of_mul nz))
      (le.trans_eq level.symm))

theorem leading_active (sol : B.Solves c₁ C) (busy : 0 < B.count (.inl J))
    (mx : x ∈ h.zone J.val B.proposal) (level : h.level x = h.age c₁)
    (nz : C x ≠ 0) : B.height J = h.age c₁ := by
  rw [B.leading sol busy mx level] at nz
  rw [B.height_target,← (h.projection (right_ne_zero_of_mul nz)).1,level]


end Bag
end GMP.Panels.FrozenChart

