import GMP.Panels.Schedule.Render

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

theorem pos_correct :
    (Kernel.positions (h.stamped ε r)).1 = a.positions ∧
      (Kernel.positions (h.stamped ε r)).2 ≤ 5+8*GMP.Tree.capacity n m := by
  simpa only [h.positions.size] using! duplicate_spec GMP.Shell.Position.blank a.positions

theorem codes_correct :
    (codes (h.stamped ε r)).1 = a.codes ∧
      (codes (h.stamped ε r)).2 ≤ 5+8*GMP.Tree.capacity n m := by
  simpa only [h.stores.size] using! duplicate_spec (0,0) a.codes

theorem gates_correct :
    (gates (h.stamped ε r)).1 = a.gates ∧
      (gates (h.stamped ε r)).2 ≤ 5+8*GMP.Tree.capacity n m := by
  simpa only [h.gates_size] using! duplicate_spec (0,0,0) a.gates

theorem flags_correct :
    (flags (h.stamped ε r)).1 = GMP.mask s ∧
      (flags (h.stamped ε r)).2 ≤ 5+8*m := by
  simpa only [GMP.size_mask] using! duplicate_spec false (GMP.mask s)

theorem bases_correct :
    (bases (h.stamped ε r)).1 = (GMP.mask s,a.positions,a.gates) ∧
      (bases (h.stamped ε r)).2 ≤ 19+24*GMP.Tree.capacity n m := by
  have out := two_spec (h.flags_correct ε r) (two_spec (h.pos_correct ε r) (h.gates_correct ε r))
  exact ⟨out.1,out.2.trans (by unfold GMP.Tree.capacity; omega)⟩

end GMP.Panels.FrozenChart
