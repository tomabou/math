import Tests.WireBirth

/-!
# Working backwards from a relay

For one source at one site, a marked relay has at most one marked
predecessor.  Duplicate copies of an arc have the same predecessor.
-/

namespace GMP.Search.Wire.Site

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry
open Atlas

attribute [local irreducible] roll slice bisect tag spot readBit combine beam paint
variable {a b : Site} {K N H i j e d f c z t τ : ℕ} {k : TypeId} {y : Pattern}
  {u v w : Pin} {q : Ink} {E F : Pin → Prop}

namespace Simple

/-- The two halves have disjoint support even for an arbitrary
selector, without a hypothesis that it was chosen by a query. -/
theorem in_gap (g : a.Valid N K H) {x : Bit}
    (n : a.tree.node i) (l : 2^d < a.tree.depth i)
    (h : emits a.board a.tree f x d i z) :
    difference a.board (a.band i d) f := by
  induction d generalizing i z with
  | zero =>
    rw [emits] at h
    obtain ⟨j,o,p,_⟩ := h
    exact (g.tiling.gap_off n l).mpr ⟨_,o,p⟩
  | succ d ih =>
    rw [emits] at h
    apply (g.tiling.halves_gap n l).mpr
    obtain ⟨r,t⟩ := g.tiling.halves n l
    exact h.imp (ih n (double_step l)) (ih r t)

theorem span_gap (g : a.Valid N K H) (h : a.carries c f k (.span a.site i d y t)) :
    difference a.board (a.band i d) f := by
  obtain ⟨_,n,r,_,_,_,e,_⟩ := h
  exact in_gap g n r.2 e

/-- The destination, its address and the position of the source
specify where a path can enter. A left port can be entered from
below only on the branch containing the source. -/
def before (a : Site) (c f : ℕ) (k : TypeId) (u : Pin) : Pin → Prop
  | .pole .. => False
  | .port _ i false .. =>
      a.tree.node i ∧ ∃ j, a.tree.parent j = i ∧ a.here c f j false ∧
        u = a.terminalIn k j f false
  | .port _ i true .. =>
      a.tree.birth i ≤ c ∧ u = a.terminalIn k i f false
  | .gate _ i r .. => u = a.terminalIn k i f r
  | .span _ i 0 y t =>
      a.tree.node (a.tree.up i 1) ∧ ∃ j, Off a.tree i 0 j ∧ regionAt a.board a.tree j f ∧
        u = .gate a.site j true y (a.pick i j t)
  | .span _ i (d+1) y t =>
      (regionAt a.board a.tree (a.tree.path i d) f ∧
        u = .span a.site i d y (a.cut i i d t)) ∨
      (¬regionAt a.board a.tree (a.tree.path i d) f ∧
        u = .span a.site (a.tree.path i d) d y (a.cut i (a.tree.path i d) d t))

theorem from_arc (g : a.Valid N K H) (arc : a.fixed u v) (l : a.carries c f k u) :
    before a c f k u v := by
  obtain ⟨i,n,d⟩ := arc
  cases d with
  | link =>
    obtain ⟨_,m,rfl,rfl⟩ := l
    exact ⟨m.2.2.resolve_left Bool.false_ne_true,rfl⟩
  | rise _ _ ok =>
    obtain ⟨_,m,rfl,rfl⟩ := l
    exact ⟨g.above n ok,i,rfl,m,rfl⟩
  | select =>
    obtain ⟨_,_,rfl,rfl⟩ := l
    rfl
  | one r _ _ o =>
    exact ⟨g.tiling.proper.ancestor n.2 r.2,_,o,l.2.1.2.1,rfl⟩
  | low => exact .inl ⟨(span_gap g l).1,rfl⟩
  | high => exact .inr ⟨(span_gap g l).2,rfl⟩

theorem deterministic (g : a.Valid N K H) (h : before a c f k u v)
    (r : before a c f k w v) : u = w := by
  cases v with
  | pole => exact h.elim
  | port _ i right =>
    cases right with
    | false =>
      obtain ⟨n,j,p,x,rfl⟩ := h
      obtain ⟨_,j',p',x',rfl⟩ := r
      rw [g.tiling.sibling n x.1 x'.1 p p' x.2.1 x'.2.1]
    | true => exact h.2.trans r.2.symm
  | gate => exact h.trans r.symm
  | span _ i d =>
    cases d with
    | zero =>
      obtain ⟨n,j,p,x,rfl⟩ := h
      obtain ⟨_,j',p',x',rfl⟩ := r
      rw [g.tiling.sibling n p.node p'.node p.above p'.above x x']
    | succ d =>
      rcases h with ⟨x,rfl⟩|⟨x,rfl⟩ <;> rcases r with ⟨t,rfl⟩|⟨t,rfl⟩
      · rfl
      · exact (t x).elim
      · exact (x t).elim
      · rfl

end Simple

end GMP.Search.Wire.Site
