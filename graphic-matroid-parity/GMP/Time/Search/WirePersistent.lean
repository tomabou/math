import GMP.Time.Search.WireGraft

/-!
# The arcs installed at an old history row never change
-/

namespace GMP.Search.Wire.Site

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j e d f c z t : ℕ} {k : TypeId} {y : Pattern}

variable {b : Site} {u v : Pin}

theorem Prefix.static (p : a.Prefix b) (n : a.tree.node i)
    (h : a.Static i u v) : b.Static i u v := by
  cases h with
  | link x y => rw [← p.site]; exact .link (p.col ▸ x) y
  | rise x y z =>
    rw [← p.site,← p.kind n.2,← p.parent _ n.2]
    exact .rise (by rw [p.col]; exact x) y (by rwa [p.parent _ n.2])
  | select x y z t w =>
    rw [← p.site]
    exact .select (by rwa [p.row]) (by rwa [p.col]) z t (by rwa [p.hit])
  | one x y z o =>
    rw [← p.site,← p.pick n.2 o.node.2]
    exact .one ((p.room n).mpr x) (by rwa [p.row]) z (p.off n.2 o)
  | low x y z =>
    rw [← p.site,← p.cut n.2 n.2]
    exact .low ((p.room n).mpr x) (by rwa [p.row]) z
  | @high d _ _ x y z =>
    rw [← p.site,← p.cut n.2 (p.proper.closed.path n.2 d),← p.path n.2]
    exact .high ((p.room n).mpr x) (by rwa [p.row]) z

theorem Graft.static (p : a.Graft b) (n : a.tree.node i) :
    b.Static i u v ↔ a.Static i u v := by
  refine ⟨?_,p.toPrefix.static n⟩
  intro h
  cases h with
  | link x y => rw [p.site]; exact .link (by rwa [p.col] at x) y
  | rise x y z =>
    rw [p.site,p.kind n.2,p.parent _ n.2]
    exact .rise (by rwa [p.col] at x) y (by rwa [p.parent _ n.2] at z)
  | select x y z t w =>
    rw [p.site]
    exact .select (by rwa [p.row] at x) (by rwa [p.col] at y) z t (by rwa [p.hit] at w)
  | one x y z o =>
    have r := p.off_old n o
    rw [p.site,p.pick n.2 r.node.2]
    exact .one ((p.room n).mp x) (by rwa [p.row] at y) z r
  | low x y z =>
    rw [p.site,p.cut n.2 n.2]
    exact .low ((p.room n).mp x) (by rwa [p.row] at y) z
  | @high d _ _ x y z =>
    rw [p.site,p.path n.2,p.cut n.2 (p.proper.closed.path n.2 d)]
    exact .high ((p.room n).mp x) (by rwa [p.row] at y) z

end GMP.Search.Wire.Site

