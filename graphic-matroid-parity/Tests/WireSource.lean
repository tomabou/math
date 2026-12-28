import Tests.WireStep

/-!
# An inlet never supplies a second path

At registration the source has one left inlet at a leaf.  Later
splits can add right inlets only at younger nodes.  Neither kind
can coincide with a relay entered through a live static arc.
-/

namespace GMP.Search.Wire.Site

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry
open Atlas

attribute [local irreducible] roll slice bisect tag spot readBit combine beam paint
variable {a b : Site} {K N H i j e d f c z t τ : ℕ} {k : TypeId} {y : Pattern}
  {u v w : Pin} {q : Ink} {E F : Pin → Prop}

namespace Simple

def First (a : Site) (c f : ℕ) (k : TypeId) (v : Pin) :=
  (∃ i, a.tree.node i ∧ v = a.terminalIn k i f false ∧
    ∀ j, a.tree.node j → a.tree.parent j = i → c < a.tree.birth j) ∨
  (∃ i, a.tree.node i ∧ v = a.terminalIn k i f true ∧ c < a.tree.birth i)

theorem First.no_entry (h : First a c f k v) (p : before a c f k u v) : False := by
  rcases h with ⟨i,_,rfl,m⟩|⟨i,_,rfl,m⟩
  · obtain ⟨_,j,jp,hj,_⟩ := p
    exact (not_le.mpr (m j hj.1 jp)) (hj.2.2.resolve_left Bool.false_ne_true)
  exact (not_le.mpr m) p.1

theorem First.persist (h : First a c f k v) (p : a.Graft b) (r : a.Fresh b c) :
    First b c f k v := by
  rcases h with ⟨i,n,rfl,m⟩|⟨i,n,rfl,m⟩
  · refine .inl ⟨i,p.node n,(p.terminal n.2 _ _ _).symm,?_⟩
    intro j d e
    by_cases old : a.tree.node j
    · rw [p.parent _ old.2] at e
      rw [p.birth _ old.2]
      exact m j old e
    exact r j ⟨d,old⟩
  exact .inr ⟨i,p.node n,(p.terminal n.2 _ _ _).symm,by rwa [p.birth _ n.2]⟩

/-- This strengthens the source invariant only for the purpose of
checking uniqueness. The reachability computation uses `Inlets` alone. -/
structure Source (a : Site) (c f : ℕ) (k : TypeId) (E : Pin → Prop) : Prop
    extends a.Inlets c f k E where
  first : ∀ v, E v → First a c f k v

theorem enter (g : a.Valid N K H) (col : a.col k) (x : f ≤ N)
    (n : a.tree.leaf i) (l : regionAt a.board a.tree i f) (age : a.Current c) :
    Source a c f k (· = a.terminalIn k i f false) := by
  refine ⟨g.enter col x n l age,?_⟩
  rintro _ rfl
  refine .inl ⟨i,n.1,rfl,?_⟩
  intro j m p
  have bad := ((g.tiling.proper.family _ _ n.1 m).mp p).1
  rw [n.2] at bad
  exact (Nat.lt_irrefl _ bad).elim

theorem Source.fork (l : Source a c f k E) (p : a.Graft b) (r : a.Fresh b c)
    (edges : ∀ v, F v ↔ E v ∨ a.inheritedIn b f k v) : Source b c f k F := by
  refine ⟨l.toInlets.fork p r edges,?_⟩
  intro v h
  rcases (edges v).mp h with z | ⟨i,n,_,z⟩
  · exact (l.first v z).persist p r
  exact .inr ⟨_,n.1,z,r i n⟩

/-- The list is written backwards. Its last member is the first
relay reached from the terminal. -/
inductive Route (a : Site) (E : Pin → Prop) : Pin → List Pin → Prop
  | start {v : Pin} : E v → Route a E v [v]
  | step {u v : Pin} {xs : List Pin} : Route a E u xs → a.fixed u v → Route a E v (v::xs)

variable {xs ys : List Pin}

theorem Route.live (h : Route a E v xs) (g : a.Valid N K H)
    (s : a.Inlets c f k E) (x : f ≤ N) : a.carries c f k v := by
  induction h with
  | start p => exact s.legal _ p
  | step _ d ih =>
    obtain ⟨_,n,m⟩ := d
    exact g.propagate x n m ih

theorem Route.exists_iff (g : a.Valid N K H) (s : a.Inlets c f k E) (x : f ≤ N) :
    (∃ xs, Route a E v xs) ↔ a.carries c f k v := by
  refine ⟨fun ⟨_,h⟩ => h.live g s x,?_⟩
  apply Delivery.complete (R:=fun u => ∃ xs, Route a E u xs) _ g
  apply s.complete
  · exact fun _ m => ⟨_,.start m⟩
  rintro i u v n h ⟨_,r⟩
  exact ⟨_,.step r ⟨i,n,h⟩⟩

theorem Route.unique (g : a.Valid N K H) (s : Source a c f k E) (x : f ≤ N)
    (h : Route a E v xs) (l : Route a E v ys) : xs = ys := by
  induction h generalizing ys with
  | start p =>
    cases l with
    | start => rfl
    | step r a =>
      exact ((s.first _ p).no_entry (from_arc g a (r.live g s.toInlets x))).elim
  | @step u v xs r a ih =>
    have p := from_arc g a (r.live g s.toInlets x)
    cases l with
    | start z => exact ((s.first _ z).no_entry p).elim
    | step q d =>
      have e := deterministic g p (from_arc g d (q.live g s.toInlets x))
      subst u
      rw [ih q]

end Simple

end GMP.Search.Wire.Site
