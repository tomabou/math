import FastLDMI.Execution.Control.Series
import FastLDMI.Blocking.Pipe.Tier.WideGrid

/-! Wide grids use twelve powers. The intermediate degree products, differences and sum all stay within the full exponent when the key comes from the finite menu. -/

namespace FastLDMI.Steps.Arithmetic
open MM Blocking.Route.Pipe.Memo.Conveyor.Scalar Blocking.Tree
variable {A : Type} {n b a i j t u v k D N R L M Q r G d x p : ℕ}

open Tier.Wide

def wideDegrees (r j : ℕ) := [240*r,6*j,4*j,240*r-4*j,240*r-6*j,240*r-10*j,240*r-14*j,
  120*r+3*j,120*r,60*r,3*j,120*r-2*j]

def widePowers (s : Curve.PairSeed) (x r j : ℕ) : Calc Slots :=
  let f := fun d => (powerRun x d).value
  let a := Curve.Sizes.mk (f (240*r)) (f (240*r)) (f (6*j)) (f (4*j))
    (f (4*j)) (f (240*r-4*j)) (f (240*r-6*j)) (f (240*r-10*j)) (f (240*r-14*j))
  ⟨⟨a,s,x,f (120*r+3*j),f (120*r),f (60*r),f (3*j),f (120*r-2*j)⟩,
    series x (wideDegrees r j)⟩

theorem wide_exact (s : Curve.PairSeed) (x r j : ℕ) :
    (widePowers s x r j).value = (assemble s x r j).value ∧
    (widePowers s x r j).record.length + 148 = (assemble s x r j).cost := by
  constructor
  · simp only [widePowers,assemble,(power_agrees _ _).1]
  simp only [widePowers,series_cost,wideDegrees,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,assemble,Control.fields,Control.callWith,Control.sendArgs,Control.produce,
    Control.returnArgs,Control.fetch1,Control.store1,Control.pass1,Control.arith1]
  omega

theorem wide_le (h : j ≤ 7*r) :
    (∀ d ∈ wideDegrees r j, d ≤ 240*r) ∧ 14*j ≤ 240*r ∧ 120*r+3*j ≤ 240*r := by
  simp [wideDegrees]
  omega

theorem wide_series (s : Curve.PairSeed) (h : j ≤ 7*r) (p : 0 < x) (m : 240*r ≤ b)
    (q : x^(240*r) ≤ b) :
    Within b (widePowers s x r j).record := series_within p m q (wide_le h).1

end FastLDMI.Steps.Arithmetic
