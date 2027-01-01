import FastLDMI.Blocking.Pipe.Scalar.Frontier

/-! Gather two panels, perform one compiled rectangular multiplication, add the base cells. The specified value is the dense sample of the virtual matrix. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

theorem delta_eq (q : List (RankOne V W K)) (i : V) (j : W) :
    delta q i j = ∑ k, (q.get k).1 i * (q.get k).2 j := by
  have h := List.map_ofFn q.get (fun a : RankOne V W K => a.1 i * a.2 j)
  rw [List.ofFn_get] at h
  rw [delta,h,List.sum_ofFn]
  rfl

def tile (s : MM.Seed) (b : ℕ) (u : Buffer V W K) (rs : List V) (cs : List W) :=
  let ρ := pack rs
  let σ := pack cs
  let q := pack u.pending
  let y := leftFactor ρ.value q.value
  let z := rightFactor σ.value q.value
  let p := s.run b y.value z.value
  let h := combine ρ.value σ.value u.base p.value
  Result.mk h.value (fields 2+3*callWith 1+ρ.cost+σ.cost+q.cost+
    2*callWith 2+y.cost+z.cost+callWith 4+p.cost+callWith 4+h.cost+produce 1)

theorem tile_cost (u : Buffer V W K) (rs : List V) (cs : List W)
    (v : Curve.Verified s a j k t C)
    (bp : 0 < b) (r : rs.length ≤ b^a) (c : cs.length ≤ b^j)
    (q : u.pending.length ≤ b^k) :
    (tile s b u rs cs).value = (fun p z => u.value (rs.get p) (cs.get z)) ∧
    (tile s b u rs cs).cost ≤ C*b^(t+1) + 250*(rs.length+cs.length+u.pending.length+
      rs.length*cs.length+rs.length*u.pending.length+u.pending.length*cs.length+1) := by
  let y : Mat K rs.length u.pending.length := fun p z => (u.pending.get z).1 (rs.get p)
  let z : Mat K u.pending.length cs.length := fun p z => (u.pending.get p).2 (cs.get z)
  obtain ⟨e,l⟩ := v bp r c q y z
  simp only [tile,leftFactor,rightFactor,combine,pack_value,MM.tabulate_uniform]
  constructor
  · dsimp only [y,z] at e
    rw [e]
    funext p k
    rw [Buffer.value,delta_eq]
    rfl
  have m := pack_cost rs
  have w := pack_cost cs
  have x := pack_cost u.pending
  dsimp only [y,z] at l
  conv_lhs => simp only [MM.loopCost,Nat.mul_add,← Nat.mul_assoc,Nat.mul_one]
  scalar_charges

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
