import GMP.Time.Search.LockerSwap

/-!
# Applying a fresh registration to just one open row
-/

namespace GMP.Search.Wire.Locker

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open Piece
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern}  {q : Ink} {x : ℕ}  {m : Canopy.Store} {b : VEB.Index} {c f n : ℕ} {p l : Piece} {v : Mini.Kit} {r : Vectors.Array2} {L : List Piece}

attribute [local irreducible] route
variable {u : Rows}

def mute : Relation := fun _ _ => False

theorem same (y : Batch) : Added y y mute := by
  refine ⟨[],by simp,?_,?_⟩
  · simp
  exact fun _ _ h => h.elim

theorem fillOne_spec (g : Ready a N K H n i m v r) (h : Piece.Valid a N p)
    (s : u[i]? = some (data a i L)) (x : Tickets) (y : Batch) :
    ∃ y' d, fillOne ((cabinet a m v r u,x,y),i,p) =
      ((cabinet a m v r (u.setIfInBounds i (data a i (L++keep a i [p]))),
        keepNote x a i (keep a i [p]),y'),d) ∧
      Added y y' mute ∧
      d+y'.size+(keepNote x a i (keep a i [p])).size ≤ y.size+x.size+17038 := by
  obtain ⟨z,d,t,w,c⟩ := route_spec g h L x y false
  have n : i < u.size := (getElem?_eq_some_iff.mp s).choose
  refine ⟨z,9+(d+(6+0+1)+1)+1,?_,w.change (by simp [mute,added]),by omega⟩
  unfold port request Print.request at t
  simp only [fillOne,cabinet,Cost.bind,Cost.frame,pull_spec s,t,write_spec n,ret]

theorem fillOne_absent (g : Ready a N K H n i m v r) (h : Piece.Valid a N p)
    (s : u[i]? = some (data a i L)) (z : ¬stays a i p) (x : Tickets) (y : Batch) :
    ∃ y' d, fillOne ((cabinet a m v r u,x,y),i,p) = ((cabinet a m v r u,x,y'),d) ∧
      Added y y' mute ∧ d+y'.size ≤ y.size+17038 := by
  obtain ⟨y',d,t,w,c⟩ := fillOne_spec g h s x y
  rw [keep_one,ite_eq_right z,List.append_nil,keepNote_nil] at t
  rw [keep_one,ite_eq_right z,keepNote_nil] at c
  have e : u.setIfInBounds i (data a i L) = u := by
    simpa [write_spec (getElem?_eq_some_iff.mp s).choose] using write_same s
  rw [e] at t
  exact ⟨_,_,t,w,by omega⟩

end GMP.Search.Wire.Locker

