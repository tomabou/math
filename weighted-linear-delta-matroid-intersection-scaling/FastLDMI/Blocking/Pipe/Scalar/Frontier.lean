import FastLDMI.Blocking.Pipe.Scalar.PackDense

/-! Factorized physical table. Rows and columns may use different address spaces. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

abbrev RankOne (V W K : Type) := (V → K) × (W → K)

structure Buffer (V W K : Type) where
  base : V → W → K
  pending : List (RankOne V W K)

def delta (u : List (RankOne V W K)) (i : V) (j : W) :=
  (u.map fun xy => xy.1 i * xy.2 j).sum

namespace Buffer
variable (u : Buffer V W K)

def value (i : V) (j : W) := u.base i j + delta u.pending i j

def add (q : List (RankOne V W K)) : Buffer V W K := ⟨u.base,q++u.pending⟩

theorem add_value (q : List (RankOne V W K)) (i : V) (j : W) :
    (u.add q).value i j = u.value i j + delta q i j := by
  simp only [add,value,delta,List.map_append,List.sum_append]
  abel

def dot (i : V) (j : W) (b : K) : List (RankOne V W K) → Result K
  | [] => ⟨b,test1+produce 1⟩
  | t::ts =>
    let r := dot i j b ts
    ⟨r.value+t.1 i*t.2 j,readNode 2+fields 4+2*arith1+callWith 4+r.cost+produce 1⟩

def probe (i : V) (j : W) : Result K :=
  let q := dot i j (u.base i j)
  let t := q u.pending
  ⟨t.value,fields 4+callWith 4+t.cost+produce 1⟩

end Buffer

def leftFactor (ρ : Fin i → V) (q : Fin k → RankOne V W K) :=
  tabulate (Bound.given i) fun u =>
    tabulate (Bound.given k) fun v =>
      Result.mk ((q v).1 (ρ u)) (4*fetch1)

def rightFactor (σ : Fin j → W) (q : Fin k → RankOne V W K) :=
  tabulate (Bound.given k) fun u =>
    tabulate (Bound.given j) fun v =>
      Result.mk ((q u).2 (σ v)) (4*fetch1)

def combine (ρ : Fin i → V) (σ : Fin j → W) (u : V → W → K) (m : Mat K i j) :=
  tabulate (Bound.given i) fun p =>
    tabulate (Bound.given j) fun q =>
      Result.mk (u (ρ p) (σ q) + m p q) (6*fetch1+arith1)

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
