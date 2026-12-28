import GMP.Panels.Schedule.Feed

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

attribute [local irreducible] charts pack

open Commit

open GMP.Cost GMP.Reduction.ArrayCode Kernel


variable (ε : Bool) (r : Kernel.Params)

theorem extraCuts_correct :
    (extraCuts (h.stamped ε r)).1 = (GMP.Tree.capacity n m,a.cuts) ∧
      (extraCuts (h.stamped ε r)).2 ≤ 7+16*GMP.Tree.capacity n m := by
  have copy := duplicate_spec Ancestry.Row.blank a.cuts
  rw [h.cuts_size] at copy
  change (GMP.Tree.capacity n m,(duplicate Ancestry.Row.blank a.cuts).1) =
     (GMP.Tree.capacity n m,a.cuts) ∧
    0 + ((duplicate Ancestry.Row.blank a.cuts).2 + 0 + 1) + 1 ≤ _
  exact ⟨Prod.ext rfl copy.1,by omega⟩

theorem render_correct :
    (render (h.stamped ε r)).1 = h.charts ∧
      (render (h.stamped ε r)).2 ≤ 32+292*GMP.Tree.capacity n m := by
  have out := consume_spec (h := cutPanel) (h.extraCuts_correct ε r)
    (x := (GMP.Tree.capacity n m,a.cuts)) (y := h.charts)
    (b := 24+276*GMP.Tree.capacity n m)
    ⟨by unfold cutPanel charts; rfl,(Ancestry.setup_spec h.fits).2.2⟩
  exact ⟨out.1,out.2.trans (by omega)⟩

end GMP.Panels.FrozenChart

