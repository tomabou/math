import FastLDMI.Blocking.Pipe.Scalar.PhysicalRead

/-! Convert a product into rank-one updates. Every factor is a dense array; reading a selected column is charged at each of its entries. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

open MM.Schur
namespace Power
variable {N q L M α β : ℕ} {θ : MM.Kernels} {ε σ τ ξ η : ℝ}

def bundle (a : Rect K m k) (b : Rect K k n) :=
  List.ofFn (fun j => ((fun i => a i j),b j))

theorem bundle_len (a : Rect K m k) (b : Rect K k n) : (bundle a b).length = k :=
  List.length_ofFn

theorem bundle_cell (a : Rect K m k) (b : Rect K k n) (i : Fin m) (j : Fin n) :
    delta (bundle a b) i j = (a*b) i j := by
  rw [delta,bundle,List.map_ofFn,List.sum_ofFn,Matrix.mul_apply];rfl

def factorCell (a : Rect K m k) (b : Rect K k n) (j : Fin k) :=
  let x := tabulate (Bound.given m) (fun i => Result.mk (a i j) (2*fetch1))
  let y := tabulate (Bound.given n) (fun i => Result.mk (b j i) (2*fetch1))
  Result.mk (x.value,y.value) (2*callWith 2+x.cost+y.cost+produce 2)

theorem factorCell_eq (a : Rect K m k) (b : Rect K k n) (j : Fin k) :
    factorCell a b j = ⟨((fun i => a i j),b j),21+m*5+n*5⟩ := by
  simp only [factorCell,MM.tabulate_uniform,Result.mk.injEq,true_and,MM.loopCost]
  scalar_charges

def factors (a : Rect K m k) (b : Rect K k n) :=
  let r := Activation.lane k true
  let y := walk (factorCell a b) r.value
  Result.mk y.value (callWith 2+r.cost+callWith 2+y.cost+produce 1)

theorem factors_value (a : Rect K m k) (b : Rect K k n) :
    (factors a b).value = bundle a b := by
  simp only [factors,walk_value,factorCell_eq,Activation.lane,if_true,bundle,List.ofFn_eq_map]

theorem factors_time (a : Rect K m k) (b : Rect K k n) :
    (factors a b).cost ≤ k*(60+m*5+n*5)+25 := by
  have x := walk_cost (n:=21+m*5+n*5) (factorCell a b) (Activation.lane k true).value
    (fun i _ => by rw [factorCell_eq])
  rw [Activation.lane_length] at x
  simp only [factors,Activation.lane_time,mul_add] at x ⊢
  scalar_charges

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
