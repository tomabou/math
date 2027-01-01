import FastLDMI.Blocking.Pipe.Scalar.FlagBlock

/-! A pointer chunk charge includes all row flag reads and scalar comparisons. No assumptions about the active rows enter the price. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : Processor} {d : Curve.Sizes}

theorem check_rule (h : Coupon s b i j k t) (p : 0 < i) (q : 0 < j)
    (u : Buffer V W K) (a : Aperture n V W) (live : Fin n → Bool) 
    (rs : List (Fin n)) (e : rs.length ≤ i) (r : u.pending.length ≤ k) :
    BlockRule j (1500*t) (check s b j u a live rs) (tests live (matrix u a) rs) := by
  let v := sample s b u (rs.map a.rows)
  have g : (rs.map a.rows).length ≤ i := by rwa [List.length_map]
  have w := sample_rule h p q u (rs.map a.rows) g r
  have z := (Nat.le_mul_of_pos_left j p).trans h.area
  have y := (Nat.le_mul_of_pos_right i q).trans h.area
  refine ⟨q,by omega,?_,?_⟩
  · intro cs l
    have c : (cs.map a.cols).length ≤ j := by rwa [List.length_map]
    simp only [check,walk_value,w.value _ c,List.map_map,Function.comp_def,detects]
  intro cs l
  have c : (cs.map a.cols).length ≤ j := by rwa [List.length_map]
  have t₀ := w.cost _ c
  have x := walk_cost (fun i => Result.mk (a.rows i) (2*fetch1+produce 1))
    rs (n:=7) (by intro i _;scalar_charges)
  have x' := index_cost a cs
  have y' := walk_cost (flag live rs) (v (cs.map a.cols)).value
    (n:=30*(rs.length+1)) (fun ys _ => flag_cost ..)
  have g' : (v (cs.map a.cols)).value.length = cs.length := by
    dsimp only [v];rw [w.value _ c,List.length_map,List.length_map]
  rw [g',Nat.mul_add,Nat.mul_comm _ (30*_), Nat.mul_assoc 30,Nat.add_mul,one_mul] at y'
  have y₂ := (Nat.mul_le_mul e l).trans h.area
  dsimp only [v] at y'
  simp only [check,walk_value]
  have u₀ : 0 < t := h.work
  change callWith 2 + _ + callWith 2 + _ + callWith 5 +
      (sample s b u (rs.map a.rows) (cs.map a.cols)).cost + callWith 3 +
      (walk (flag live rs) (sample s b u (rs.map a.rows) (cs.map a.cols)).value).cost +
      produce 1 ≤ 1500*t
  simp only [fetch1,produce,fields,store1,returnArgs,pass1] at x x'
  scalar_charges

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
