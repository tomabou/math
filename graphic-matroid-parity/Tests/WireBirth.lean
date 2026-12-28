import GMP.Time.Search.WireRenew

/-!
# The birth operation itself is included in a left selection

A registration can cause the very split whose outlet admits it.  No
assumption that the clock is past the birth of the whole tree is needed.
-/

namespace GMP.Search.Wire.Site

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry
open Atlas

attribute [local irreducible] roll slice bisect tag spot readBit combine beam paint
variable {a b : Site} {K N H i j e d f c z t τ : ℕ} {k : TypeId} {y : Pattern}
  {u v w : Pin} {q : Ink} {E F : Pin → Prop}

namespace AtBirth

theorem leaf_eq (g : b.Valid N K H) (m : b.tree.leaf j) (n : b.tree.leaf i)
    (x : regionAt b.board b.tree j f) (w : regionAt b.board b.tree i f) : j = i := by
  obtain ⟨t,m',o⟩ := g.tiling.owner_path m n.1 x w
  cases t with
  | zero => exact o
  | succ t =>
    have l := g.tiling.proper_branch m.1 m'
    rw [o,n.2] at l
    omega

/-- There is only one possible region for a newly inherited outlet,
and its birth time is bounded by the registration number of the source. -/
theorem locate (r : a.Refines b) (g : b.Valid N K H) (m : b.tree.leaf j)
    (x : regionAt b.board b.tree j f) (u : a.inheritedOut b q y v)
    (l : b.carries c f k v) :
    a.created b j ∧ a.held q (b.tree.parent j) ∧ b.tree.birth j ≤ c ∧
      b.directOut q y j false v := by
  obtain ⟨i,n,h,t,o,rfl⟩ := u
  have e := leaf_eq g m (r.child_leaf i n) x l.2.1.2.1
  subst i
  exact ⟨n,h,l.2.1.2.2.resolve_left Bool.false_ne_true,_,o,rfl⟩

/-- Exact clock criterion for the actual new arcs to the sink. -/
theorem admitted_iff (r : a.Refines b) (g : b.Valid N K H) (u : b.row y)
    (p : validInk N q) (l : f ≤ N) (m : b.tree.leaf j) (x : regionAt b.board b.tree j f) :
    b.delivers c f k (a.inheritedOut b q y) ↔
      a.created b j ∧ a.held q (b.tree.parent j) ∧ b.tree.birth j ≤ c ∧
      ¬b.held q j ∧ b.matched q y f k := by
  constructor
  · rintro ⟨v,o,h⟩
    obtain ⟨n,s,t,z⟩ := locate r g m x o h
    exact ⟨n,s,t,((g.local_iff n.1 u p l).mp ⟨_,z,h⟩).2⟩
  rintro ⟨n,s,t,z⟩
  obtain ⟨v,o,h⟩ := (g.local_iff (c:=c) (k:=k) (r:=false) n.1 u p l).mpr
    ⟨⟨n.1,x,.inr t⟩,z⟩
  exact ⟨v,⟨_,n,s,o⟩,h⟩

/-- At a matching outlet the first admitted clock is exactly the
birth of the child. This applies even when the whole tree is not current. -/
theorem first (r : a.Refines b) (g : b.Valid N K H) (u : b.row y)
    (p : validInk N q) (l : f ≤ N) (n : a.created b j) (x : regionAt b.board b.tree j f)
    (s : a.held q (b.tree.parent j)) (w : ¬b.held q j) (z : b.matched q y f k) :
    (∀ c, b.delivers c f k (a.inheritedOut b q y) ↔ b.tree.birth j ≤ c) ∧
    b.delivers (b.tree.birth j) f k (a.inheritedOut b q y) := by
  have h : ∀ c, b.delivers c f k (a.inheritedOut b q y) ↔ b.tree.birth j ≤ c := by
    intro c
    rw [admitted_iff r g u p l (r.child_leaf j n) x]
    exact ⟨fun d => d.2.2.1, fun t => ⟨n,s,t,w,z⟩⟩
  exact ⟨h,(h _).mpr le_rfl⟩

end AtBirth

end GMP.Search.Wire.Site
