import GMP.Time.Search.WirePersistent

/-!
# Old selector values are unchanged by later splits
-/

namespace GMP.Search.Wire.Site

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j e d f c z t : ℕ} {k : TypeId} {y : Pattern}

attribute [local irreducible] emits hit

def live (a : Site) : Pin → Prop
  | .pole .. => False
  | .port r i .. | .gate r i .. => a.site = r ∧ a.tree.node i
  | .span r i d .. => a.site = r ∧ a.tree.node i ∧ a.room i d

theorem energized {v : Pin} (u : a.carries c f k v) : a.live v := by
  cases v with
  | pole => contradiction
  | port => exact ⟨u.1,u.2.1.1⟩
  | gate => exact ⟨u.1,u.2.1.1⟩
  | span => exact ⟨u.1,u.2.1,u.2.2.1⟩

namespace Graft

variable {b : Site} (p : a.Graft b)
include p

theorem signal (n : a.tree.node i) (q : a.room i d) (r : Bit) :
    emits b.board b.tree f r d i t ↔ emits a.board a.tree f r d i t := by
  induction d generalizing i t with
  | zero =>
    rw [emits,emits]
    constructor
    · rintro ⟨j,o,x,u⟩
      have v := p.off_old n o
      refine ⟨j,v,by rwa [p.region v.node.2] at x,?_⟩
      change value (dot 5 (b.directTag j f) (b.pick i j t)) = r at u
      rw [p.tag v.node.2,p.pick n.2 v.node.2] at u
      exact u
    rintro ⟨j,o,x,u⟩
    refine ⟨j,p.off n.2 o,by rwa [p.region o.node.2],?_⟩
    change value (dot 5 (b.directTag j f) (b.pick i j t)) = r
    rw [p.tag o.node.2,p.pick n.2 o.node.2]
    exact u
  | succ d ih =>
    have h := double_step q.2
    have m : a.tree.node (a.tree.path i d) := p.proper.ancestor n.2 h
    have z : a.room (a.tree.path i d) d := by
      refine ⟨Nat.lt_of_succ_lt q.1,?_⟩
      rw [Canopy.Tree.path,p.proper.distance n.2]
      have v := q.2
      rw [Nat.pow_succ] at v
      omega
    rw [emits,emits,p.path n.2]
    refine or_congr ?_ ?_
    · change emits _ _ _ _ _ _ (b.cut i i d t) ↔ _
      rw [p.cut n.2 n.2]
      exact ih n ⟨Nat.lt_of_succ_lt q.1,h⟩
    change emits _ _ _ _ _ _ (b.cut i (a.tree.path i d) d t) ↔ _
    rw [p.cut n.2 m.2]
    exact ih m z

theorem carries {v : Pin} (h : a.live v) :
    b.carries c f k v ↔ a.carries c f k v := by
  cases v with
  | pole => contradiction
  | port =>
    rw [Site.carries,Site.carries,p.site,p.here h.2,p.tag h.2.2]
  | gate =>
    rw [Site.carries,Site.carries,p.site,p.here h.2,p.tag h.2.2,p.hit,p.row]
  | span =>
    rw [Site.carries,Site.carries,p.site,p.room h.2.1,p.row,p.film,
      iff_of_true (p.node h.2.1) h.2.1]
    simp only [p.signal h.2.1 h.2.2]

end Graft

end GMP.Search.Wire.Site

