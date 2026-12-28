import GMP.Panels.FutureNames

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

namespace Forecast

variable {h} {B : h.Bag} (f : B.Forecast D Q)


theorem cover (u : Shell.Frame (h.lengths Q) D) :
    ∃ j, together f j = h.formName D (display B Q) u := by
  rcases u with i|(i|z)
  · obtain ⟨j,eq⟩ := get_slot (B := B) i
    have e := congrArg (fun p => h.inlet p.1 p.2.1) eq
    rcases j with j|j
    · exact ⟨inl (inl j),e⟩
    · exact ⟨inr (inl j),e⟩
  · obtain ⟨j,eq⟩ := get_slot (B := B) i
    have e := congrArg (fun p => h.outlet p.1 p.2.1 p.2.2) eq
    rcases j with j|j
    · exact ⟨inl (inr (inl j)),e⟩
    · exact ⟨inr (inr (inl j)),e⟩
  by_cases prior : z.val ∈ B.spent
  · obtain ⟨i,eq⟩ := Sheet.spent_iff.mp prior
    exact ⟨inl (inr (inr i)),congrArg h.supply eq⟩
  exact ⟨inr (inr (inr ⟨z.val,mem_sdiff.mpr ⟨z.property,prior⟩⟩)),rfl⟩

end Forecast
end GMP.Panels.FrozenChart

