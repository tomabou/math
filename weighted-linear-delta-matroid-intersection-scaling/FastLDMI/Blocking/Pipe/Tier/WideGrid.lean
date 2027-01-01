import FastLDMI.Blocking.Pipe.Tier.WideSharp

/-! The data used to drive a wide epoch.  The tag for a full-column batch specifies a bound on the dimension of a single multiplication, not on the total inner rank. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section



open OAI.LinearAlgebra.MatrixExponent
open Boarding Format
namespace Wide
variable {r N n C L M G p b u v w m a q k t i j : ℕ} {θ : MM.Kernels}
    {E : MM.Seed} {d : Curve.Sizes} {z : Kit} {x : Curve.Schedule}
    {K : Type} [Field K] [DecidableEq K] {ε : ℝ}

structure Slots where
  area : Curve.Sizes
  seeds : Curve.PairSeed
  base : ℕ
  grain : ℕ
  root : ℕ
  fourth : ℕ
  speed : ℕ
  panel : ℕ

def grid (s : Curve.PairSeed) (b r j : ℕ) : Slots :=
  let d := Curve.Sizes.mk (b^(240*r)) (b^(240*r)) (b^(6*j)) (b^(4*j))
    (b^(4*j)) (b^(240*r-4*j)) (b^(240*r-6*j)) (b^(240*r-10*j)) (b^(240*r-14*j))
  ⟨d,s,b,b^(120*r+3*j),b^(120*r),b^(60*r),b^(3*j),b^(120*r-2*j)⟩

def assemble (s : Curve.PairSeed) (b r j : ℕ) : Result Slots :=
  let n := MM.Bank.repeated b (240*r)
  let g := MM.Bank.repeated b (6*j)
  let l := MM.Bank.repeated b (4*j)
  let w := MM.Bank.repeated b (240*r-4*j)
  let t := MM.Bank.repeated b (240*r-6*j)
  let k := MM.Bank.repeated b (240*r-10*j)
  let u := MM.Bank.repeated b (240*r-14*j)
  let h := MM.Bank.repeated b (120*r+3*j)
  let q := MM.Bank.repeated b (120*r)
  let a := MM.Bank.repeated b (60*r)
  let p := MM.Bank.repeated b (3*j)
  let e := MM.Bank.repeated b (120*r-2*j)
  let d := Curve.Sizes.mk n.value n.value g.value l.value l.value w.value t.value k.value u.value
  ⟨⟨d,s,b,h.value,q.value,a.value,p.value,e.value⟩,
    fields 2+12*(3*arith1+callWith 2+fetch1)+2*pass1+produce 9+produce 8+
      n.cost+g.cost+l.cost+w.cost+t.cost+k.cost+u.cost+h.cost+q.cost+a.cost+p.cost+e.cost⟩

theorem assemble_value (s : Curve.PairSeed) (b r j : ℕ) :
    (assemble s b r j).value = grid s b r j := by
  simp [assemble,grid,MM.Bank.repeated_eq]

theorem assemble_cost (s : Curve.PairSeed) (b : ℕ) (h : j ≤ 7*r) :
    (assemble s b r j).cost ≤ 22000*r+400 := by
  simp only [assemble,MM.Bank.repeated_eq,fields,fetch1,callWith,sendArgs,arith1,pass1,produce,
    store1,returnArgs]
  omega

structure Capacity (z : Slots) : Prop where
  positive : 0 < z.base
  global : z.area.globalRank = z.area.capacity
  width : z.area.localRank = z.area.levels
  side : z.panel*z.panel = z.area.side
  depth : z.root*z.root = z.area.capacity
  small : z.fourth*z.fourth = z.root
  rate : z.speed*z.speed = z.area.successes
  inner : z.grain = z.root*z.speed
  limit : z.area.successes ≤ z.fourth
  scale : z.area.levels*z.area.levels*z.area.levels = z.area.successes*z.area.successes
  weight : z.area.levels*z.area.successes ≤ z.root
  chunk : z.grain ≤ z.area.bulk
  product : z.panel*z.area.side*z.area.successes = z.area.capacity*z.root

theorem capacity (s : Curve.PairSeed) (p : 0 < b) (h : j ≤ 7*r) :
    Capacity (grid s b r j) := by
  constructor <;> simp only [grid,←pow_add]
  all_goals first | exact p | rfl | exact Nat.pow_le_pow_right p (by omega) | congr 1 <;> omega

end Wide

end
end FastLDMI.Blocking.Tree.Tier
