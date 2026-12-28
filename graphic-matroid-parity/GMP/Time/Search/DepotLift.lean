import GMP.Time.Search.DepotWires

/-!
# All earlier assigned pairs remain assigned at each split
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
variable {a : Site} {K N H i j d t : ℕ} {g : Rates} {u₀ u₁ : Pin} {x' : Tickets} {y₀ y₁ y₂ : Batch} {E F : Piece → Pin → Prop} {z z' : Rack} {w : Canopy.Plan} {k : TypeId} {y : Pattern}  {q : Ink} {x : Tickets} {y' : Batch}  {m : Canopy.Store} {b : Site} {idx : VEB.Index} {c n : ℕ} {f : Four} {p l : Piece} {v : Mini.Kit} {r : Vectors.Array2} {L : List Piece} {u : Rows} {o : Parcel.Directory} {T : ℕ}

def inherited (a b : Site) : Posts := fun p =>
  if p.src then a.inheritedIn b p.rank p.col
  else a.inheritedOut b p.path p.row

def lift (a b : Site) (E : Posts) : Posts := fun p v => E p v ∨ inherited a b p v

theorem Frame.meets (h : a.Prefix b) : Piece.meets b p l ↔ Piece.meets a p l :=
  and_congr_right fun _ => and_congr_right fun _ => h.matched

theorem Frame.edge (h : a.Prefix b) (u : a.tree.node i) :
    Piece.edge b i p l ↔ Piece.edge a i p l := by
  unfold Piece.edge
  rw [Frame.meets h,h.birth _ u.2]

namespace Cut
variable (h : Cut g z i w)
include h

theorem preserve (m : Canopy.Store) (b : VEB.Index)
    (e : localPair z p l) : localPair (settled z i w m b) p l := by
  obtain ⟨j,u,v,a'⟩ := e
  have n := (archived.mp u).2.1
  refine ⟨j,?_,?_,(Frame.edge h.adjust.toPrefix n).mpr a'⟩
  · rw [h.archive_old n]; exact u
  rw [h.archive_old n]; exact v

theorem age (m : p ∈ z.history) :
    z.site.Fresh (z.site.expand i w) p.time := by
  intro j x
  rw [Site.created_birth h.leaf.1 x]
  exact h.now.2 _ m

theorem links (q : Wired g z E) (m : p ∈ z.history) :
    Joined (z.site.expand i w) g.size p (lift z.site (z.site.expand i w) E p) := by
  cases b : p.src with
  | true =>
    simp only [Joined,b,ite_true]
    apply (q.inlet m b).fork h.adjust.toGraft (h.age m)
    intro u; simp [lift,inherited,b]
  | false =>
    simp only [Joined,b,Bool.false_eq_true,ite_false]
    apply (q.outlet m b).fork h.adjust (q.good.expand h.leaf h.balance h.now.1) (h.age m)
    intro u; simp [lift,inherited,b]

theorem wired (q : Wired g z E) (m : Canopy.Store) (b : VEB.Index) :
    Wired g (settled z i w m b) (lift z.site (z.site.expand i w) E) := by
  refine ⟨q.good.expand (w:=w) h.leaf h.balance h.now.1,
    q.index.split (v:=w) q.good.layout h.tile h.leaf h.balance,
    fun _ x => (Frame.valid h.adjust.toPrefix).mpr (q.valid _ x),fun _ x => h.links q x,?_⟩
  intro p l r s u
  rcases q.cover r s ((Frame.meets h.adjust.toPrefix).mp u) with ⟨v,e,t⟩|x
  · exact .inl ⟨v,.inl e,(h.adjust.toGraft.carries (q.active s e)).mpr t⟩
  exact .inr (h.preserve _ _ x)

end Cut

end GMP.Search.Depot

