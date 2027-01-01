import FastLDMI.Blocking.Pipe.Scalar.Contacts

/-! Localize every cell after a dense sample. Projection masks cost two scalar comparisons and a Boolean test per entry. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

theorem maskTile_value (u : Buffer V W K) (rs : List (Port V)) (cs : List (Query W)) :
    (maskTile rs cs (fun i j => u.value (rs.get i).site (cs.get j).site)).value =
    cs.map (response u rs) := by
  rw [←map_range cs (response u rs)]
  simp only [maskTile,localize,pack_value,walk_value]
  apply List.map_congr_left
  intro i _
  exact map_range rs (fun r => cell u r (cs.get i))

theorem maskTile_cost (rs : List (Port V)) (cs : List (Query W))
    (A : Mat K rs.length cs.length) :
    (maskTile rs cs A).cost ≤ 140*(rs.length*cs.length+rs.length+cs.length+1) := by
  have a := pack_cost rs
  have b := pack_cost cs
  have q := walk_cost (localize (pack rs).value (pack cs).value A) (List.finRange cs.length)
    (n:=rs.length*50+5) (by
      intro v _
      have y := walk_cost
        (fun p => Result.mk (if opens ((pack rs).value p) ((pack cs).value v) then A p v else 0)
          (8*fetch1+2*test1+arith1+test1+produce 1)) (List.finRange rs.length) (n:=25)
          (by intro p _;scalar_charges)
      rw [List.length_finRange] at y
      exact y)
  rw [List.length_finRange, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc,
    Nat.mul_comm cs.length rs.length] at q
  simp only [maskTile]
  scalar_charges

theorem projectRows_cost (rs : List (Port V)) : (projectRows rs).cost ≤ rs.length*32+5 :=
  walk_cost _ _ (n:=7) (by intro i _;scalar_charges)

theorem projectColumns_cost (cs : List (Query W)) : (projectColumns cs).cost ≤ cs.length*32+5 :=
  walk_cost _ _ (n:=7) (by intro i _;scalar_charges)

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
