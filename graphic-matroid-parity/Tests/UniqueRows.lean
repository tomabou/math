import Tests.WireRoutes
import GMP.Time.Search.DepotExpansion

/-!
# A contact occurs in at most one local graph

The archive of a parent row survives all later splits. New rows
cannot admit two inherited endpoints. At the first joint registration
only the leaf containing the source rank is a candidate.
-/

namespace GMP.Search.Depot

open GMP.Cluster hiding Shape
open GMP.Cost hiding keep
open GMP.Queries.Digit
open GMP.Search.Geometry hiding Site
open Wire Wire.Piece Wire.Locker
open Atlas
open scoped Classical
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d t c : ℕ} {g : Rates} {x x' : Tickets}
    {y y₀ y₁ : Batch} {E F : Posts} {z z' : Rack} {w : Canopy.Plan}
    {m : Canopy.Store} {idx : VEB.Index} {p l o : Piece} {v : Mini.Kit}
    {r : Vectors.Array2} {u : Rows} {Q : Pin → Prop}

def AtRow (z : Rack) (p l : Piece) (i : ℕ) :=
  p ∈ archive z i ∧ l ∈ archive z i ∧ Piece.edge z.site i p l

structure Unshared (z : Rack) (E : Posts) (p l : Piece) : Prop where
  same : ∀ ⦃i j⦄, AtRow z p l i → AtRow z p l j → i = j
  apart : ∀ ⦃i⦄, AtRow z p l i → ¬routed z.site E p l

theorem AtRow.current (h : AtRow z p l i) (g : z.site.tree.Proper)
    (a : z.site.Current p.time ∨ z.site.Current l.time) :
    z.site.tree.leaf i ∧ regionAt z.site.board z.site.tree i p.rank ∧
      z.site.held l.path i := by
  obtain ⟨m,n,⟨s,t,_⟩,_⟩ := h
  have u := (archived.mp m).2
  have v := (archived.mp n).2
  refine ⟨?_,(seen_point s).mp u.2.1.2,(stays_path t).mp v.2.1⟩
  rcases a with a|a
  · exact ((belongs_now g a).mp u).1
  exact ((belongs_now g a).mp v).1

theorem Unshared.recent (h : Wired g z E) (m : p ∈ z.history) (n : l ∈ z.history)
    (a : z.site.Current p.time ∨ z.site.Current l.time) : Unshared z E p l := by
  constructor
  · intro i j d e
    have q := d.current h.good.tiling.proper a
    have r := e.current h.good.tiling.proper a
    exact Site.AtBirth.leaf_eq h.good q.1 r.1 q.2.1 r.2.1
  intro i d y
  obtain ⟨r,s,t⟩ := d.current h.good.tiling.proper a
  have out := h.outlet n d.2.2.1.2.1
  have f := (h.valid _ m).rank
  rcases a with a|a
  · exact ((out.full f a r s).mp y).1 t
  obtain ⟨v,h',e⟩ := y
  have k := (out.age v h').mpr (a _ (out.active v h').home)
  exact ((out.full f a r s).mp ⟨v,h',forward_carries k e⟩).1 t

theorem AtRow.prior (h : AtRow (settled z i w m idx) p l j)
    (d : Cut g z i w) (u : p ∈ z.history) (v : l ∈ z.history) : AtRow z p l j := by
  obtain ⟨s,t,e⟩ := h
  by_cases n : z.site.tree.node j
  · rw [d.archive_old n] at s t
    exact ⟨s,t,(Frame.edge d.adjust.toPrefix n).mp e⟩
  have fresh : z.site.created (z.site.expand i w) j := ⟨(archived.mp s).2.1,n⟩
  exact (e.2 ⟨d.age u j fresh,d.age v j fresh⟩).elim

theorem Unshared.cut (h : Unshared z E p l) (d : Cut g z i w)
    (a : Wired g z E) (u : p ∈ z.history) (v : l ∈ z.history)
    (m : Canopy.Store) (idx : VEB.Index) :
    Unshared (settled z i w m idx) (lift z.site (z.site.expand i w) E) p l := by
  refine ⟨fun _ _ x y => h.same (x.prior d u v) (y.prior d u v),?_⟩
  intro j x y
  have old := x.prior d u v
  apply h.apart old
  have s := old.2.2.1.2.1
  apply ((a.outlet v s).old d.adjust.toGraft (d.age u)
    (F := lift z.site (z.site.expand i w) E l) ?_).mp y
  intro t
  simp [lift,inherited,s]

theorem AtRow.before (h : AtRow (z.withPiece u o) p l i)
    (m : p ∈ z.history) (n : l ∈ z.history) : AtRow z p l i :=
  ⟨archived.mpr ⟨m,(archived.mp h.1).2⟩,archived.mpr ⟨n,(archived.mp h.2.1).2⟩,h.2.2⟩

theorem Unshared.register (h : Unshared z E p l)
    (m : p ∈ z.history) (n : l ∈ z.history) (a : z.okay o.time)
    (u : Rows) (Q : Pin → Prop) :
    Unshared (z.withPiece u o) (install E o Q) p l := by
  refine ⟨fun _ _ x y => h.same (x.before m n) (y.before m n),?_⟩
  intro i x t
  rw [routed,old_install a n] at t
  exact h.apart (x.before m n) t

end GMP.Search.Depot
