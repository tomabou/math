import GMP.Time.Search.DepotStage

/-!
# Emitting the tickets of distinct active rows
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

abbrev Dispatch := (Cabinet × Logs) × Piece × Four

def place (z : Rack) (v : Mini.Kit) (r : Vectors.Array2) (u : Rows) (p : Piece)
    (f : Four) (x : Tickets) (y : Batch) : Dispatch :=
  ((cabinet z.site z.canopy v r u,x,y),p,f)

def dispatch (z : ℕ × Dispatch) : Run Dispatch :=
  Cost.bind (Flight.selectRank ((false,0),z.2.2.2,z.1)) fun j =>
  Cost.branch (guard (z.2.2.2,z.1,j)) (fun _ => ret z.2) (fun _ =>
    Cost.bind (Cost.frame fillOne (z.2.2,z.2.1,j,z.2.2.1)) fun u => ret (u.2,u.1))

def distribute (z : Dispatch) : Run (Cabinet × Logs) :=
  Cost.bind (Cost.loop 4 (fun t r => dispatch (t,r)) z) fun p => ret p.1

theorem dispatch_checked : Checked Bit dispatch := by
  certify_cost [Flight.selectRank_expr,guard_expr,fillOne_checked]

theorem distribute_checked : Checked Bit distribute := by certify_cost [dispatch_checked]

noncomputable def draft (z : Rack) (p : Piece) (f : Four) (x : Tickets) : ℕ → Tickets
  | 0 => x
  | t+1 => if Visited f t (item f t) then draft z p f x t
    else keepNote (draft z p f x t) z.site (item f t) (keep z.site (item f t) [p])

def rent (g : Rates) (z : Rack) (u : Rows) (x : Tickets) (y : Batch) :=
  y.size + x.size + tax g.threshold u * rate g z.site

attribute [local irreducible] fillOne

theorem dispatch_step (h : Ready g z v r) (a : Piece.Valid z.site g.size p)
    (e : OwnerList z p f) (y : Batch) (x : Tickets) (w : t < 4)
    (b : Packed z p f t u) :
    ∃ u' y' d, dispatch (t,place z v r u p f (draft z p f x t) y) =
      (place z v r u' p f (draft z p f x (t+1)) y',d) ∧ Packed z p f (t+1) u' ∧
      Added y y' mute ∧ d + rent g z u' (draft z p f x (t+1)) y' ≤
        rent g z u (draft z p f x t) y + 17070 + 24*rate g z.site := by
  obtain ⟨n,_⟩ := owner_list h a e w
  obtain ⟨j,c⟩ := Flight.selectRank_spec false 0 t f
  change _ = item f t at j
  obtain ⟨y₀,q⟩ := guard_spec f w (item f t)
  let price := (Flight.selectRank ((false,0),f,t)).2
  have pr : price ≤ 7 := c
  by_cases m : Visited f t (item f t)
  · rw [draft,ite_eq_left m]
    refine ⟨u,y,price+(21+0+1)+1,?_,b.skip m,same _,by omega⟩
    simp only [dispatch,place,Cost.bind,Cost.branch,j,y₀.mpr m,q,ite_true,ret,price]
  obtain ⟨y',d,k,i,l⟩ := fillOne_spec (h.row n.1) a (b.hit m n) (draft z p f x t) y
  rw [draft,ite_eq_right m]
  refine ⟨filledRow z p u (item f t),y',price+(21+(d+0+1)+1)+1,?_,b.put n,i,?_⟩
  · simp only [dispatch,place,Cost.bind,Cost.branch,j,Bool.eq_false_iff.mpr (mt y₀.mp m),
      q,Bool.false_eq_true,ite_false,Cost.frame,k,ret,price,filledRow]
  have k := Nat.mul_le_mul_right (rate g z.site) (tax_bounded (b.hit m n) g.threshold p)
  rw [Nat.add_mul] at k
  unfold rent filledRow
  omega

end GMP.Search.Depot

