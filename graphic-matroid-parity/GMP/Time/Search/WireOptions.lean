import GMP.Time.Search.WireKnobs

/-!
# Mark and cardinality tests, including repeated marks
-/

namespace GMP.Search.Wire.Print

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open GMP.Search.Indexing
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern} {u v : Pin} {q : Ink} {x : ℕ} {r w : Bool} {m : Canopy.Store}

attribute [local irreducible] spot constCode paint

theorem options_spec (g : Given a N K H i m) (p : validInk N q) :
    ∃ b d, options (table a m i q) = (b,d) ∧ Options a i q b ∧ d ≤ 16560 := by
  obtain ⟨d,w,h⟩ := Atlas.read_spec g.records g.node a.board (marks a.board q)
  let s := a.board
  let r := a.place i
  let t := score s a.tree (marks s q) i
  let e := item (marks s q) t.2
  have eN := (mark_valid g.valid.graphic p (item_listed (marks s q) t.2)).2
  obtain ⟨l,u⟩ := Parcel.checkLarge_spec g.valid.layout (g.valid.tiling.valid _ g.node)
  obtain ⟨z,b⟩ := Flight.selectRank_spec false 0 t.2 (marks s q)
  change _ = e at z
  have c := (paint_spec s N q e eN).2
  have x := (constCode_price (paint s q e).1).2
  have y := (spot_price g.valid.layout.toLayout g.valid.graphic
    (g.valid.tiling.bounded g.node) q).2
  let out : Info := ((decide (t.1=0),(Parcel.checkLarge (s,r)).1),
    (spot ((s,r),q)).1,(constCode (paint s q e).1).1)
  let cost := 1+(14+(d+(1+((Flight.selectRank ((false,0),marks s q,t.2)).2+
    ((paint s q e).2+(1+((spot ((s,r),q)).2+0+1)+1)+1)+1)+1)+1)+1)+1
  refine ⟨out,cost,?_,⟨decide_eq_true_iff.trans (unmarked g.node q),l,rfl,rfl⟩,?_⟩
  · have u' : (Parcel.checkLarge (a.board,(a.tree.data i).1)).2 = 14 := u
    change Atlas.read (((m,a.board),marks a.board q),i) = (t,d) at w
    unfold options table
    dsimp only [request]
    simp only [Cost.bind,g.records.row g.node.2,u',w,Cost.eq,options.exprPaintF,ret]
    change (Flight.selectRank ((false,0),marks a.board q,t.2)).1 = e at z
    change (constCode (paint a.board q e).1).2 = 1 at x
    rw [z,x]
    rfl
  change (spot ((s,r),q)).2 ≤ 16384 at y
  unfold cost
  omega

end GMP.Search.Wire.Print

