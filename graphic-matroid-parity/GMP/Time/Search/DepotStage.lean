import GMP.Time.Search.DepotFirst

/-!
# The active rows during one registration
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
variable {a : Site} {K N H i j d t : ℕ} {g : Rates} {z z' : Rack} {w : Canopy.Plan} {k : TypeId} {y : Pattern}  {q : Ink} {x : Tickets} {y' : Batch}  {m : Canopy.Store} {b : Site} {idx : VEB.Index} {c n : ℕ} {f : Four} {p l : Piece} {v : Mini.Kit} {r : Vectors.Array2} {L : List Piece} {u : Rows} {o : Parcel.Directory} {T : ℕ}

noncomputable def stage (z : Rack) (p : Piece) (f : Four) (t i : ℕ) :=
  z.entries i ++ (if Visited f t i then keep z.site i [p] else [])

structure Packed (z : Rack) (p : Piece) (f : Four) (t : ℕ) (u : Rows) : Prop where
  width : u.size = z.site.tree.count
  read : ∀ i, z.site.tree.leaf i → u[i]? = some (data z.site i (stage z p f t i))

noncomputable def filledRow (z : Rack) (p : Piece) (u : Rows) (i : ℕ) : Rows :=
  u.setIfInBounds i (data z.site i (z.entries i ++ keep z.site i [p]))

namespace Packed

theorem start (h : Ready g z v r) (p : Piece) (f : Four) : Packed z p f 0 z.rows := by
  refine ⟨h.width,?_⟩
  intro i n
  simpa [stage,Visited] using h.storage i n

variable (h : Packed z p f t u)
include h

theorem skip (e : Visited f t (item f t)) : Packed z p f (t+1) u := by
  refine ⟨h.width,?_⟩
  intro j n
  rw [h.read j n,stage,stage,visited_succ,or_iff_left_of_imp (fun w => w ▸ e)]

theorem hit (e : ¬Visited f t (item f t)) (n : z.site.tree.leaf (item f t)) :
    u[item f t]? = some (data z.site (item f t) (z.entries (item f t))) := by
  rw [h.read _ n,stage,ite_eq_right e,List.append_nil]

theorem put (n : z.site.tree.leaf (item f t)) :
    Packed z p f (t+1) (filledRow z p u (item f t)) := by
  refine ⟨by simp [filledRow,h.width],?_⟩
  intro j l
  rw [filledRow,Array.getElem?_setIfInBounds,h.width]
  by_cases w : item f t = j
  · subst j
    rw [stage,ite_eq_left (visited_succ.mpr (.inr rfl)),ite_eq_left rfl,ite_eq_left n.1.2]
  rw [ite_eq_right w,h.read j l,stage,stage,visited_succ,or_iff_left w]

end Packed

theorem Ready.register (h : Ready g z v r) (a : Piece.Valid z.site g.size p)
    (e : OwnerList z p f) (c : allClear g z (p.tokens z.site.board) 4)
    (d : Packed z p f 4 u) : Ready g (z.withPiece u p) v r := by
  have m (i) (l : z.site.tree.leaf i) :
      stage z p f 4 i = (z.withPiece u p).entries i := by
    change _ = keep z.site i (z.history++[p])
    rw [keep_append,stage]
    by_cases b : Visited f 4 i
    · rw [ite_eq_left b]; rfl
    have y : ¬stays z.site i p := fun x => b (owners_cover h e l x.2)
    rw [ite_eq_right b,keep_one,ite_eq_right y]
    rfl
  refine ⟨⟨h.toBound,h.bank,h.enough,h.place,?_,d.width⟩,?_,?_⟩
  · intro q b
    change q ∈ z.history++[p] at b
    rcases List.mem_append.mp b with n|w
    · exact h.legal q n
    rw [List.mem_singleton.mp w]
    exact a
  · intro i l
    have u' := d.read i l
    rw [m i l] at u'
    exact u'
  intro i l
  rw [Rack.tokens,← m i l,stage]
  change (labels z.site i _).length ≤ _
  rw [labels_append,List.length_append]
  have q := h.bound i l
  unfold Rack.tokens at q
  by_cases b : Visited f 4 i
  · rw [ite_eq_left b,keep_one]
    split
    next y =>
      obtain ⟨t,v,w⟩ := y.2
      have s := c t v _ l w
      have u' := spots_le z.site i p
      rw [show labels z.site i [p] = spots z.site i p by simp [labels]]
      unfold Rack.tokens at s
      omega
    exact q
  rw [ite_eq_right b]
  exact q

end GMP.Search.Depot

