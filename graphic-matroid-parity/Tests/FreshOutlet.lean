import GMP.Time.Search.WireRenew

/-!
# Uniqueness of the fresh outlet carrying a given source

The first unmarked region determines its parent, which lies in one
reported zone. Within a branching zone the same region determines
the direct gate. Marked leaves are handled separately.
-/

namespace GMP.Search.Wire.Site

open GMP.Cluster hiding Shape
open GMP.Search.Geometry Atlas Cliff

attribute [local irreducible] roll slice bisect tag spot readBit beam

variable {a : Site} {N K H c f i j : ℕ} {k : TypeId} {q : Ink} {y : Pattern}
  {r : Bool} {v v' : Pin} {z : Zone} {zs : List Zone}

/-- The two alternatives for a direct gate have disjoint conditions. -/
theorem directOut.unique (h : a.directOut q y j r v) (h' : a.directOut q y j r v') :
    v = v' := by
  obtain ⟨t,u,rfl⟩ := h
  obtain ⟨w,x,rfl⟩ := h'
  rcases u with ⟨n,rfl⟩ | ⟨m,_,rfl⟩ <;> rcases x with ⟨l,rfl⟩ | ⟨p,_,rfl⟩
  · rfl
  · exact (n p).elim
  · exact (l m).elim
  · rfl

private theorem direct_region (h : a.directOut q y j r v) (u : a.carries c f k v) :
    regionAt a.board a.tree j f := by
  obtain ⟨_,_,rfl⟩ := h
  exact u.2.1.2.1

private theorem one_zone {w : Zone} {t : Atlas.Tree}
    (simple : (zs.flatMap (parents t)).Nodup)
    (hz : z ∈ zs) (hw : w ∈ zs) (pz : j ∈ parents t z) (pw : j ∈ parents t w) :
    z = w := by
  induction zs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.flatMap_cons,List.nodup_append] at simple
    rcases List.mem_cons.mp hz with rfl|tailz <;> rcases List.mem_cons.mp hw with rfl|tailw
    · rfl
    · exact (simple.2.2 _ pz _ (List.mem_flatMap.mpr ⟨_,tailw,pw⟩) rfl).elim
    · exact (simple.2.2 _ pw _ (List.mem_flatMap.mpr ⟨_,tailz,pz⟩) rfl).elim
    · exact ih simple.2.1 tailz tailw

namespace Valid

variable (g : a.Valid N K H)
include g

private theorem in_zone (d : a.readsZone q z)
    (x : a.openOut q y z v) (u : a.carries c f k v)
    (x' : a.openOut q y z v') (u' : a.carries c f k v') : v = v' := by
  rcases z with ⟨(_|_),t,b⟩
  · change v = .span .. at x
    change v' = .span .. at x'
    exact x.trans x'.symm
  change Atlas.branch _ _ _ t at d
  obtain ⟨l,p,h,e⟩ := x
  obtain ⟨m,s,j,e'⟩ := x'
  have a₁ := g.tiling.child d.1 p
  have a₂ := g.tiling.child d.1 s
  have l₁ : a.tree.parent l = t := (g.tiling.proper.family _ _ d.1 a₁).mpr p
  have l₂ : a.tree.parent m = t := (g.tiling.proper.family _ _ d.1 a₂).mpr s
  have t₁ : Border a.board a.tree (marks a.board q) l := ⟨l₁ ▸ d,a₁,h⟩
  have t₂ : Border a.board a.tree (marks a.board q) m := ⟨l₂ ▸ d,a₂,j⟩
  have same := g.tiling.border_unique t₁ t₂ (direct_region e u) (direct_region e' u')
  subst m
  exact e.unique e'

private theorem beam_unique (m : a.covers q zs) (u : a.row y) (p : validInk N q)
    (r : GMP.Cluster.Valid N f)
    (x : a.beams q y zs v) (b : a.carries c f k v)
    (x' : a.beams q y zs v') (b' : a.carries c f k v') : v = v' := by
  obtain ⟨z,h,o⟩ := x
  obtain ⟨z',h',o'⟩ := x'
  obtain ⟨⟨j,t,d,s⟩,_⟩ := (g.open_iff (m.valid z h) u p r.2).mp ⟨v,o,b⟩
  obtain ⟨⟨j',t',d',s'⟩,_⟩ := (g.open_iff (m.valid z' h') u p r.2).mp ⟨v',o',b'⟩
  have same := g.tiling.border_unique t t' d d'
  subst j'
  have zones := one_zone m.simple h h' s s'
  subst z'
  exact g.in_zone (m.valid z h) o b o' b'

private theorem at_leaf (n : a.tree.leaf i) (h : regionAt a.board a.tree i f)
    (x : a.points q y v) (b : a.carries c f k v) : a.directOut q y i true v := by
  obtain ⟨j,m,_,d⟩ := x
  obtain ⟨t,l,e⟩ := g.tiling.owner_path n m.1 h (direct_region d b)
  cases t with
  | zero =>
    change i = j at e
    rwa [e]
  | succ t =>
    have z := g.tiling.proper_branch n.1 l
    rw [e,m.2] at z
    omega

theorem fresh_unique (m : a.covers q zs) (u : a.row y) (p : validInk N q)
    (r : GMP.Cluster.Valid N f) (n : a.tree.leaf i) (h : regionAt a.board a.tree i f)
    (hv : a.freshOut q y zs v ∧ a.carries c f k v)
    (hv' : a.freshOut q y zs v' ∧ a.carries c f k v') : v = v' := by
  rcases hv with ⟨x|x,b⟩ <;> rcases hv' with ⟨x'|x',b'⟩
  · exact g.beam_unique m u p r x b x' b'
  · exact (((g.beams_iff m u p r n h).mp ⟨_,x,b⟩).1
      ((g.points_iff u p r.2 n h).mp ⟨_,x',b'⟩).1).elim
  · exact (((g.beams_iff m u p r n h).mp ⟨_,x',b'⟩).1
      ((g.points_iff u p r.2 n h).mp ⟨_,x,b⟩).1).elim
  · exact (g.at_leaf n h x b).unique (g.at_leaf n h x' b')

end Valid

end GMP.Search.Wire.Site
