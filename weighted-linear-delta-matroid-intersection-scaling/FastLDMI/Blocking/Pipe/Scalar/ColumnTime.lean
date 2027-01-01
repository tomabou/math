import FastLDMI.Blocking.Pipe.Scalar.FetchColumns

/-! Projected rows and destination addresses are paid explicitly. The last partial batch receives one additional product allowance. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

theorem weighted (h : 0 < j) (p : j ≤ k) (q : n*j ≤ k) (u : t ≤ a*(n+1)*(m+1)) :
    t*j ≤ 2*a*k*(m+j) := by
  have w : (n+1)*j ≤ 2*k := by rw [Nat.add_mul,one_mul];omega
  calc
    _ ≤ a*(n+1)*(m+1)*j := Nat.mul_le_mul_right _ u
    _ = a*((n+1)*j)*(m+1) := by ring
    _ ≤ a*(2*k)*(m+j) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ w) (Nat.add_le_add_left h _)
    _ = _ := by ring

theorem rows_exact (u : Buffer V W K) (a : Aperture n V W) (i : Fin n) :
    response u (List.ofFn a.rows) (a.cols i) = List.ofFn (matrix u a i) := by
  rw [response,List.map_ofFn];rfl

theorem index_cost (a : Aperture n V W) (ids : List (Fin n)) :
    (walk (fun i => Result.mk (a.cols i) (2*fetch1+produce 1)) ids).cost ≤ ids.length*32+5 :=
  walk_cost _ _ (n:=7) (by intro i _;scalar_charges)

theorem cast_many (u : Buffer V W K) (a : Aperture n V W) (ids : List (Fin n)) :
    (walk (castTable n) (ids.map (fun i => List.ofFn (matrix u a i)))).cost ≤
      ids.length*(80*(n+1)+25)+5 := by
  have h := walk_cost (castTable n) (ids.map (fun i => List.ofFn (matrix u a i)))
    (n:=80*(n+1)) (by
      intro c m
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp m
      exact castTable_cost _ _ (List.length_ofFn ..))
  rwa [List.length_map] at h

theorem fetch_overhead {a₀ a₁ a₂ : ℕ}
    (p : a₀ ≤ n*32+5) (q : a₁ ≤ m*32+5) (r : a₂ ≤ m*(80*(n+1)+25)+5) :
    fetch1+callWith 1+a₀+callWith 2+a₁+callWith 3+callWith 2+a₂+produce 1 ≤ 
    250*(n+1)*(m+1) := by
  simp only [fetch1,callWith,fields,sendArgs,pass1,produce,returnArgs,store1]
  nlinarith

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
