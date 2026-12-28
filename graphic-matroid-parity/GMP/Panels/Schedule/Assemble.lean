import GMP.Panels.Schedule.Directory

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


variable (ε : Bool) {r : Kernel.Params} {L : GMP.Trail.Library} {c : ℕ}

theorem library_correct
    (issued : (GMP.Trail.prepare (GMP.Trail.source h)).1 = L ∧
      (GMP.Trail.prepare (GMP.Trail.source h)).2 ≤ c)
    (r : Kernel.Params) :
    (library (h.stamped ε r)).1 = L ∧
      (library (h.stamped ε r)).2 ≤ 47+308*GMP.Tree.capacity n m+c := by
  have out := consume_spec (h := GMP.Trail.prepare) (two_spec (h.codes_correct ε r)
    (two_spec (h.pos_correct ε r) (h.render_correct ε r))) issued
  exact ⟨out.1,out.2.trans (by omega)⟩

theorem parts_correct
    (issued : (GMP.Trail.prepare (GMP.Trail.source h)).1 = L ∧
      (GMP.Trail.prepare (GMP.Trail.source h)).2 ≤ c)
    (length : r.1 = 2*k+1) :
    (parts (h.stamped ε r)).1 = (((GMP.mask s,a.positions,a.gates),h.charts),
       (h.pack,h.pack.1.1),L) ∧
      (parts (h.stamped ε r)).2 ≤ 248+2072*GMP.Tree.capacity n m+c := by
  have out := two_spec (two_spec (h.bases_correct ε r) (h.render_correct ε r))
    (two_spec (h.records_correct ε length) (h.library_correct ε issued r))
  exact ⟨out.1,out.2.trans (by omega)⟩

end GMP.Panels.FrozenChart

