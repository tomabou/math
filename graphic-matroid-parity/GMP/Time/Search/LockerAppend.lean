import GMP.Time.Search.LockerTickets

/-!
# Charging a record with its complete set of marked ranks
-/

namespace GMP.Search.Wire.Locker

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open Piece
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern}  {q : Ink} {x : ℕ}  {m : Canopy.Store} {b : VEB.Index} {c f n : ℕ} {p l : Piece} {v : Mini.Kit} {r : Vectors.Array2} {L : List Piece}

structure Ready (a : Site) (N K H n i : ℕ)
    (m : Canopy.Store) (v : Mini.Kit) (r : Vectors.Array2) : Prop extends Print.Given a N K H i m where
  loaded : Loaded a K n v r

variable (g : Ready a N K H n i m v r) (h : Piece.Valid a N p)
include g h
attribute [local irreducible] record weigh

theorem append_spec (L : List Piece) (x : Tickets) :
    ∃ d, append ((request a m v r i,data a i L,x),p,a.place i,p.tokens a.board) =
      ((request a m v r i,data a i (L++[p]),keepNote x a i [p]),d) ∧ d ≤ 288 := by
  obtain ⟨t,c⟩ := record_spec g.toGiven g.loaded h
  obtain ⟨d,w,e⟩ := weigh_spec a i p (labels a i L)
  refine ⟨(record ((Print.request a m i,v,r),p)).2+(4+(4+(d+0+1)+1)+1)+1,?_,by omega⟩
  simp only [append,request,data,Cost.bind,Cost.frame,Cost.appendCell,t,ret]
  dsimp only [target] at w
  simp only [Print.request] at w ⊢
  simp only [w,labels_append]
  have e₁ : L.toArray.push p = (L++[p]).toArray := Array.toList_inj.mp (by simp)
  have e₂ : x.push (note a i p) = keepNote x a i [p] := Array.toList_inj.mp (by simp [keepNote])
  rw [e₁,← e₂,show labels a i [p] = spots a i p by simp [labels]]
  rfl

end GMP.Search.Wire.Locker
