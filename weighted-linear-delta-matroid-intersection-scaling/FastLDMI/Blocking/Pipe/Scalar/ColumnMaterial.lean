import FastLDMI.Blocking.Pipe.Scalar.ColumnTime

/-! A single materialization request obtains exactly the requested columns, in order, without assuming distinct addresses. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : Processor} {d : Curve.Sizes}

theorem fetch_spec (h : Coupon s b i j k t) (p : 0 < i) (q : 0 < j)
    (u : Buffer V W K) (a : Aperture n V W) (ids : List (Fin n))
    (e : n ≤ i) (r : u.pending.length ≤ k) :
    (fetch s b j u a ids).value = ids.map (matrix u a) ∧
    (fetch s b j u a ids).cost*j ≤ 225500*t*(ids.length+j) := by
  let rs := List.ofFn a.rows
  let cs := ids.map a.cols
  have v := sample_rule h p q u rs (by rw [show rs.length = n from List.length_ofFn ..];exact e) r
  obtain ⟨z,g⟩ := batches_spec v cs
  have y : (batches j (sample s b u rs) cs).value = ids.map (fun i => List.ofFn (matrix u a i)) := by
    rw [z,List.map_map]
    exact List.map_congr_left (fun i _ => rows_exact u a i)
  simp only [fetch,labels_value,walk_value]
  constructor
  · dsimp only [rs,cs] at y
    rw [y,List.map_map]
    exact List.map_congr_left (fun i _ => castTable_value _)
  have c := fetch_overhead (labels_cost a.rows) (index_cost a ids) (cast_many u a ids)
  have w := weighted q ((Nat.le_mul_of_pos_left j p).trans h.area)
    ((Nat.mul_le_mul_right j e).trans h.area) c
  dsimp only [rs,cs] at y g
  rw [List.length_map] at g
  rw [y]
  rw [show 225500*t*(ids.length+j) =
    250*(900*t)*(ids.length+j) + 2*250*t*(ids.length+j) by ring]
  refine le_trans ?_ (Nat.add_le_add g w)
  exact le_of_eq (by ring)

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
