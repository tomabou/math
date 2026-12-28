import GMP.Near.Respond.Match

/-!
# Coverage in the actual reply array

At a common first-coordinate terminal one direct address suffices.
At an ordinary host the query visits the row's column, then uses
the second-coordinate covering path inside that column.
-/

namespace GMP.Near.Respond

open GMP.Cluster GMP.Cost GMP.Near.Fixed GMP.Near.Visit GMP.Near.Codec GMP.Near.Route
open GMP.Near.Partition GMP.Reduction.ArrayCode

def Covers (g : Graph) (out : Reply) (r : ℕ) :=
  ∃ u b, issued out u b ∧ Near.contains g u r

variable {k i a j r : ℕ} {z : Both k} {g : Graph} {v : Data k}
    {f b : Bool} {u : Typed.Vertex} {out : Reply} {p : Host}

theorem Match.direct_cover (h : Match f z g v out) (hi : i < secondSize k z.1)
    (hj : j < count k v) (same : (atStop f z i).1 = (station f k (v,j)).1)
    (row : (atStop f z i).2.2.1 = true) (query : (station f k (v,j)).2.2.1 = true) :
    Covers g out (i/z.1.L) := by
  have post := h.sent.direct hj query
  rw [h.y] at post
  have id : direct f z i = early v (station f k (v,j)) := by
    rw [Partition.direct,early,h.x,same]
  have m := h.graph.slots.early hi row
  rw [id] at m
  exact ⟨_,_,post,h.graph.via (h.earlyFit hj query) .refl m⟩

theorem Match.ordinary_cover (h : Match f z g v out) (hi : i < secondSize k z.1)
    (hj : j < count k v) (same : (atStop f z i).1 = (station f k (v,j)).1)
    (row : (atStop f z i).2.1 = true) (query : (station f k (v,j)).2.1 = true) :
    Covers g out (i/z.1.L) := by
  let a := (atStop f z i).2.2.2
  have small : a < 32 := by
    unfold a
    rw [(h.atRow hi).number]
    exact code_lt ..
  have left := h.graph.data.loaded hi
  have right := h.right hj small query
  have eq : (z.2.entry i).1.1 = (localEntry v j a).1.1 := by
    rw [h.graph.data.owner hi,owner _ _ _ f]
    change channel (atStop f z i) = _
    rw [channel,ite_eq_left row,Codec.list,same]
  obtain ⟨u,w,reg,send,walk⟩ := second_published h.graph.data.built.sound
    h.graph.data.built.fit left right eq
  have fit : Typed.Fits z.y w := by
    obtain ⟨t,_,enabled,val⟩ := send
    rw [← val]
    exact offer_fit (emit_sound z.y _ (!f) false _ enabled) right h.graph.data.built.sound
  have send' : Codec.Published (!f) false v.1.z.y (localEntry v j a) w := by rwa [h.y]
  obtain ⟨b,post⟩ := h.sent.offer hj small query send'
  rw [h.y] at post
  exact ⟨_,_,post,h.graph.via fit walk (h.graph.slots.offer hi row reg)⟩

theorem Match.covers (h : Match f z g v out) (hr : r < z.1.1.M)
    (same : (row z.1.1.1 r).1 = v.1.q.1) : Covers g out r := by
  have left := h.graph.data.first.loaded hr
  have eq : (z.1.2.entry r).1.1 = (one v).1.1 := (h.graph.data.first.owner hr).trans same
  rcases first_cover h.graph.data.first.built.sound left h.left eq with
      ⟨p,a,b⟩|⟨p,a,b⟩
  · obtain ⟨i,hi,eq,whereRow⟩ := h.rowStation hr a.1.1
    obtain ⟨j,hj,whereQuery⟩ := h.queryStation b.1.1
    rw [← eq]
    apply h.ordinary_cover hi hj (whereRow.trans whereQuery.symm)
    · apply (h.atRow hi).normal.mpr
      rwa [eq,whereRow]
    apply (h.see hj).normal.mpr
    rwa [whereQuery]
  obtain ⟨i,hi,eq,whereRow⟩ := h.rowStation hr a.1.1
  obtain ⟨j,hj,whereQuery⟩ := h.queryStation b.1.1
  rw [← eq]
  apply h.direct_cover hi hj (whereRow.trans whereQuery.symm)
  · apply (h.atRow hi).direct.mpr
    rwa [eq,whereRow]
  apply (h.see hj).direct.mpr
  rwa [whereQuery]

end GMP.Near.Respond
