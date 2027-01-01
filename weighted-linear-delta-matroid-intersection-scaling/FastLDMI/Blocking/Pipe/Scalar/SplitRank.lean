import FastLDMI.Blocking.Pipe.Scalar.Chunk

/-! Split pending rank by traversing the update list in order.  The first block adds to the stored table.  Further blocks use a constant zero base and add their answers entry by entry. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K]
    {a b c i j k n t m r ε δ G C H A B P : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

def addRows (x y : Mat K i j) :=
  tabulate (Bound.given i) fun v =>
    tabulate (Bound.given j) fun u =>
      Result.mk (x v u + y v u) (4*fetch1+arith1+produce 1)

theorem addRows_eq (x y : Mat K i j) :
    (addRows x y).value = (fun v u => x v u + y v u) ∧
    (addRows x y).cost ≤ 20*(i*j+i+1) := by
  simp only [addRows,MM.tabulate_uniform]
  refine ⟨trivial,?_⟩
  simp only [MM.loopCost,fields,fetch1,arith1,produce,store1,returnArgs,pass1]
  ring_nf
  omega

def splitRank (s : MM.Seed) (b h : ℕ) (rs : List V) (cs : List W)
    (u : Buffer V W K) : Result (Mat K rs.length cs.length) :=
  let a := front h u.pending
  let t := tile s b ⟨u.base,a.value.1⟩ rs cs
  let time := fields 2+callWith 2+a.cost+fields 2+produce 2+callWith 5+t.cost+test1+test1
  if p : 0 < h ∧ a.value.2 ≠ [] then
    have : a.value.2.length < u.pending.length := by
      simp only [a,front_value] at p ⊢
      rw [List.length_drop]
      have z := List.length_pos_of_ne_nil p.2
      rw [List.length_drop] at z
      omega
    let d := splitRank s b h rs cs ⟨fun _ _ => 0,a.value.2⟩
    let e := addRows t.value d.value
    ⟨e.value,time+produce 2+callWith 6+d.cost+callWith 2+e.cost+produce 1⟩
  else ⟨t.value,time+produce 1⟩
termination_by u.pending.length

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar

