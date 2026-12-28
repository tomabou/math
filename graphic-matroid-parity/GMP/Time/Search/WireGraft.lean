import GMP.Time.Search.WirePrefix

/-!
# No old node acquires a new sibling
-/

namespace GMP.Search.Wire.Site

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j e d f c z t : ℕ} {k : TypeId} {y : Pattern}

structure Graft (a b : Site) extends Prefix a b where
  keep : ∀ i j, a.tree.node i → b.tree.node j →
    b.tree.parent j = a.tree.parent i → a.tree.node j

theorem grow (v : a.tree.Proper) (m : a.tree.leaf i) (u : Canopy.Plan) :
    Graft a (a.expand i u) := by
  refine ⟨expand_prefix v i u,?_⟩
  intro r j n q h
  change (a.tree.split i u).node j at q
  change (a.tree.split i u).parent j = a.tree.parent r at h
  rcases Canopy.Tree.cases_node q with x|⟨z,t,rfl⟩
  · exact x
  rw [Canopy.Tree.parent,Canopy.Tree.entered _ _ _ t] at h
  have b := ((v.family i r m.1 n).mp h.symm).1
  rw [m.2] at b
  omega

namespace Prefix

variable {b : Site} (p : a.Prefix b)
include p

theorem off (n : i < a.tree.count) (v : Off a.tree i 0 j) : Off b.tree i 0 j :=
  ⟨p.node v.node,by rw [p.parent _ v.node.2,p.up n]; exact v.above,v.side⟩

theorem tag (n : i < a.tree.count) (f : ℕ) : b.directTag i f = a.directTag i f := by
  rw [directTag,p.board,p.place n,directTag]

theorem terminal (n : i < a.tree.count) (k : TypeId) (f : ℕ) (r : Bool) :
    b.terminalIn k i f r = a.terminalIn k i f r := by
  rw [terminalIn,p.site,p.tag n,terminalIn]

theorem hit : b.hit = a.hit := by unfold Site.hit; rw [p.film]

theorem kind (n : i < a.tree.count) (z : ℕ) : b.kind i z = a.kind i z := by
  rw [Site.kind,p.board,p.place n,p.parent _ n,p.place (p.proper.closed _ n),Site.kind]

theorem pick (n : i < a.tree.count) (t : j < a.tree.count) (r : ℕ) :
    b.pick i j r = a.pick i j r := by
  rw [Site.pick,p.board,p.place t,p.band n,Site.pick]

theorem cut (n : i < a.tree.count) (t : j < a.tree.count) (d r : ℕ) :
    b.cut i j d r = a.cut i j d r := by
  rw [Site.cut,p.board,p.band t,p.band n,Site.cut]

end Prefix

theorem Graft.off_old {b : Site} (p : a.Graft b) (n : a.tree.node i) (v : Off b.tree i 0 j) :
    Off a.tree i 0 j := by
  have e := v.above.trans (p.up n.2 1)
  have q := p.keep _ _ n v.node e
  exact ⟨q,(p.parent _ q.2).symm.trans e,v.side⟩

end GMP.Search.Wire.Site

