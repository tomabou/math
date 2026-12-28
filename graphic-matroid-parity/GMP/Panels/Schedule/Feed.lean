import GMP.Panels.Schedule.Prepare
import GMP.Panels.Schedule.Supply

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


def feed (_h : FrozenChart G s t k a) (ε : Bool) (r : Kernel.Params) : Feed :=
  ((r,ε),GMP.mask s,a)

def stamped (ε : Bool) (r : Kernel.Params) : Scope :=
  (h.feed ε r,(GMP.Tree.capacity n m,k+1,6*GMP.Tree.capacity n m))

abbrev pre (ε : Bool) (r : Kernel.Params) (L : GMP.Trail.Library) : Pre :=
  (h.feed ε r,L,h.pack.1.1)

theorem stamp_feed (ε : Bool) (r : Kernel.Params) :
    Kernel.stamp (h.feed ε r) = ((GMP.Tree.capacity n m,k+1,6*GMP.Tree.capacity n m),6) := by
  rw [Kernel.stamp_eq]
  simp only [feed,h.positions.size,h.round]

include h

theorem scan_limit : a.scans.size ≤ GMP.Tree.capacity n m := by
  have lim := (Frozen.Scans.once h.ok.1.1.good (GMP.Tree.capacity n m)).length_le_card
  rw [GMP.Search.Names.width] at lim
  rw [h.scans,Frozen.Scans.output,List.size_toArray,List.length_map]
  unfold GMP.Tree.capacity at *
  omega

theorem gates_size : a.gates.size = GMP.Tree.capacity n m :=
  Routes.Paths.Data.capacity h.image

theorem cuts_size : a.cuts.size = 2*GMP.Tree.capacity n m := h.fits.size

end GMP.Panels.FrozenChart
