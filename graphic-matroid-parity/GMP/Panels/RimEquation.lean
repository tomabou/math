import GMP.Panels.RimReflect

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


/-- The leading solution on the full support passes every exposed
boundary equation of the committed prefix. -/
theorem equation (run : Change.Lineage G.matrix s t h.code) (sol : B.Solves c₁ C)
    (unused : B.Unused c₁) (v : B.Rim) :
    h.plate (B.endpoint v) c₁ =
      ∑ w : B.Rim, B.scale C c₁ w * h.plate (B.endpoint v) (B.endpoint w) := by
  by_cases tie : B.gauge v + h.age c₁ = 2*k+1
  · rw [B.reflect sol unused tie,B.sum_leading run sol (c₂ := B.endpoint v) tie]
    apply sum_congr rfl
    intro w _
    by_cases nz : B.scale C c₁ w = 0
    · simp [nz]
    obtain ⟨p,e,now⟩ := B.endpoint_now v
    have grade : h.age (some p) + B.gauge w = 2*k+1 := by
      rw [← e,B.scale_level nz]
      exact tie
    rw [e,B.now_port now grade]
  have off : h.plate (B.endpoint v) c₁ = 0 := by
    by_contra ne
    exact tie (h.contact_grade _ _ ne)
  rw [off]
  symm
  apply sum_eq_zero
  intro w _
  by_contra hit
  have grade := h.contact_grade _ _ (right_ne_zero_of_mul hit)
  apply tie
  rw [← B.scale_level (left_ne_zero_of_mul hit)]
  exact grade


end Bag
end GMP.Panels.FrozenChart

