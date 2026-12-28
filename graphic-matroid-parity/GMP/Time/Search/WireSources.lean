import GMP.Time.Search.WireStatic

/-!
# Port contents and ages of static relay vertices
-/

namespace GMP.Search.Wire.Site

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j e d f c z t : ℕ} {k : TypeId} {y : Pattern} {u v : Pin}

structure Valid (a : Site) (N K H : ℕ) : Prop where
  layout : GMP.Near.Physical a.board N K H
  graphic : Incidence a.board N
  tiling : Tiling a.board K H a.tree
  bound : a.site ≤ K
  age : ∀ i, a.tree.node i → a.tree.parent i ≠ 0 →
    a.tree.birth (a.tree.parent i) ≤ a.tree.birth i

def openAt (a : Site) (c i : ℕ) (w : Bool) := w = true ∨ a.tree.birth i ≤ c

def here (a : Site) (c f i : ℕ) (w : Bool) :=
  a.tree.node i ∧ regionAt a.board a.tree i f ∧ a.openAt c i w

/-- The exact set of energized pins for one source of first-order
kind k and second-coordinate rank f, admitted at step c. -/
def carries (a : Site) (c f : ℕ) (k : TypeId) : Pin → Prop
  | .pole .. => False
  | .port r i w k' z => a.site = r ∧ a.here c f i w ∧ k = k' ∧ a.directTag i f = z
  | .gate r i w y t => a.site = r ∧ a.here c f i w ∧ a.row y ∧ t < 34 ∧
      a.hit y k (a.directTag i f) t
  | .span r i d y t => a.site = r ∧ a.tree.node i ∧ a.room i d ∧ a.row y ∧ t < 1024 ∧
      ∃ b, emits a.board a.tree f b d i t ∧ acceptsAt a.film y k b

namespace Valid

variable (w : Valid a N K H)
include w

theorem above (n : a.tree.node i) (h : a.tree.parent i ≠ 0) :
    a.tree.node (a.tree.parent i) :=
  ⟨Nat.pos_of_ne_zero h,w.tiling.proper.closed i n.2⟩

theorem inherited (x : a.here c f i false) (h : a.tree.parent i ≠ 0) :
    a.here c f (a.tree.parent i) false :=
  ⟨w.above x.1 h,w.tiling.above (w.above x.1 h) x.1 rfl x.2.1,
    x.2.2.imp_right (fun m => (w.age _ x.1 h).trans m)⟩

theorem conveys (n : a.tree.node i) (h : a.tree.parent i ≠ 0)
    (fN : f ≤ N) (x : regionAt a.board a.tree i f) :
    a.kind i (a.directTag i f) = a.directTag (a.tree.parent i) f :=
  roll_exact w.layout.toLayout w.graphic (w.tiling.bounded n)
    (w.tiling.bounded (w.above n h))
    (fun _ _ => w.tiling.above (w.above n h) n rfl) fN x

theorem can_see (n : a.tree.node i) (q : a.room i d) : Small K (a.band i d) :=
  w.tiling.small n q.2

end Valid

end GMP.Search.Wire.Site

