import GMP.Panels.Schedule.Copies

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


variable (ε : Bool) {r : Kernel.Params}

theorem directory_eq (length : r.1 = 2*k+1) :
    directory (h.stamped ε r) = GMP.Shell.setup a.positions a.scans m (2*k+1) (k+1) := by
  have e : a.palette.m = m := congrArg Prod.snd h.dimensions
  change GMP.Shell.setup a.positions a.scans a.palette.m r.1 (k+1) = _
  rw [e,length]

theorem directory_correct (length : r.1 = 2*k+1) :
    (directory (h.stamped ε r)).1 = h.pack ∧
      (directory (h.stamped ε r)).2 ≤ 138+1416*GMP.Tree.capacity n m := by
  have out := (GMP.Shell.setup_spec h.layout a.scans (k+1)).2
  rw [h.positions.size] at out
  rw [h.directory_eq ε length]
  have size := h.scan_limit
  refine ⟨by unfold pack; rfl,out.trans ?_⟩
  unfold GMP.Tree.capacity at *
  omega

theorem records_correct (length : r.1 = 2*k+1) :
    (records (h.stamped ε r)).1 = (h.pack,h.pack.1.1) ∧
      (records (h.stamped ε r)).2 ≤ 144+1448*GMP.Tree.capacity n m := by
  have copy := duplicate_spec GMP.Shell.Meta.blank h.pack.1.1
  rw [h.row_count] at copy
  have out := consume_spec (h := fun b => keep b (duplicate GMP.Shell.Meta.blank b.1.1))
    (h.directory_correct ε length) (y := (h.pack,h.pack.1.1)) (b := 5+8*numRows n m)
    ⟨Prod.ext rfl copy.1,copy.2⟩
  exact ⟨out.1,out.2.trans (by unfold numRows numRecords GMP.Tree.capacity; omega)⟩

end GMP.Panels.FrozenChart

