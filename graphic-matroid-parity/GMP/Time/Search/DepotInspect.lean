import GMP.Time.Search.DepotCuts

/-!
# All storage and price guarantees of a preparatory visit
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
variable {a : Site} {K N H i j d t : ℕ} {g : Rates} {z z' : Rack} {w : Canopy.Plan} {k : TypeId} {y : Pattern}  {q : Ink} {x : Tickets} {y' : Batch}  {m : Canopy.Store} {b : Site} {idx : VEB.Index} {c f n : ℕ} {p l : Piece} {v : Mini.Kit} {r : Vectors.Array2} {L : List Piece} {u : Rows} {o : Parcel.Directory} {T : ℕ}

def due (g : Rates) (z : Rack) (x : Tickets) (y : Batch) :=
  y.size + x.size + credit g z

attribute [local irreducible] force release

theorem check_step {u : Rack} {x₀ : Tickets} {y₀ : Batch} (l : Cuts g c u x₀ y₀ z x y')
    (h : Ready g z v r) (a : z.okay c) {e : ℕ} (s : GMP.Cluster.Valid g.size e) :
    let i := (z.map e).2
    ∃ z' x' y d, check (unpacked z v r x y' i g.size c,g.threshold) =
      (Rack.state z' v r x' y,d) ∧ Cuts g c u x₀ y₀ z' x' y ∧ Ready g z' v r ∧
      z'.okay c ∧ Clear g z' e ∧ d+due g z' x' y ≤ due g z x y'+11 := by
  let i := (z.map e).2
  have j : z.site.tree.leaf i := (h.index.locate e s).1
  have sz : (unpacked z v r x y' i g.size c).2.2.size = (z.tokens i).length :=
    List.size_toArray
  dsimp only
  change ∃ z' x' y d, check (unpacked z v r x y' i g.size c,g.threshold) = _ ∧ _
  simp only [check,Cost.bind,Cost.size,sz,Cost.branch,Cost.lt,decide_eq_true_eq]
  by_cases k : (z.tokens i).length < g.threshold
  · rw [ite_eq_left k,release_spec h j]
    refine ⟨z,x,y',11,rfl,l,h,a,?_,by omega⟩
    intro t n m
    rw [← h.index.unique n m]
    exact k
  obtain ⟨w,m,b,t,d,f,z₀,r₀,u₀,y₀',c₀⟩ := force_spec h j (le_of_not_gt k) a x y'
  rw [ite_eq_right k,f]
  have q := z₀.funded h m b
  have now := z₀.clock h m b
  rw [r₀] at now
  refine ⟨_,_,_,1+(1+d+1)+1,rfl,.step m b l z₀ r₀ y₀',u₀,now,
    z₀.at_owner _ _ h.index rfl,?_⟩
  unfold due
  omega

theorem inspect_step {u : Rack} {x₀ : Tickets} {y₀ : Batch} (l : Cuts g c u x₀ y₀ z x y')
    (h : Ready g z v r) (a : z.okay c) {e : ℕ} (s : GMP.Cluster.Valid g.size e) :
    ∃ z' x' y d, inspect (z.state v r x y',g.size,g.threshold,c,e) =
      (Rack.state z' v r x' y,d) ∧ Cuts g c u x₀ y₀ z' x' y ∧ Ready g z' v r ∧
      z'.okay c ∧ Clear g z' e ∧ d+due g z' x' y ≤ due g z x y'+114+151*VEB.layers g.size := by
  obtain ⟨z',x',y,d,k,m,t,u',w,b⟩ := check_step l h a s
  have r := (h.owner s).2
  refine ⟨z',x',y,(Fast.owner (z.book,e)).2+(9+d+1)+1,?_,m,t,u',w,by omega⟩
  rw [inspect_eq h _ s,k]

end GMP.Search.Depot

