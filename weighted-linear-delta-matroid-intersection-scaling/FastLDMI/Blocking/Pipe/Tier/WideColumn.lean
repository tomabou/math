import FastLDMI.Blocking.Pipe.Tier.WidePost

/-! Evaluate all requested columns by padding the inner and the short outer dimension to their maximum.  The other dimension is handled by square panels. -/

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

open Physical
open MM.Schur (eliminate)
namespace Shuttle
variable {x : Physical N K} {U : Finset (Fin N)} {A : Sq K N}

theorem zeros (h : k ≤ m) (f : Fin m → K) (g : Fin k → K)
    (v : ∀ i : Fin k, f (i.castLE h) = g i) (z : ∀ i : Fin m, k ≤ i.val → f i = 0) :
    ∑ i, f i = ∑ i, g i := by
  let D := univ.filter fun i : Fin m => i.val < k
  have e : ∑ i ∈ D, f i = ∑ i, f i := sum_subset (subset_univ D)
    (fun i t y => z _ (le_of_not_gt (fun a => y (mem_filter.mpr ⟨t,a⟩))))
  rw [←e]
  symm
  apply sum_bij (fun i _ => i.castLE h)
  · intro i _
    exact mem_filter.mpr ⟨mem_univ _,i.isLt⟩
  · intro i _ j _ y
    exact Fin.ext (congrArg (Fin.val (n:=m)) y)
  · intro i t
    exact ⟨⟨i.val,(mem_filter.mp t).2⟩,mem_univ _,rfl⟩
  exact fun i _ => (v i).symm

/-- Expose the measured length definitionally in array types. -/
def measured {V : Type} (xs : List V) := Result.mk xs.length (lengthRun xs).cost

theorem measured_eq {V : Type} (xs : List V) : measured xs = lengthRun xs := by
  unfold measured
  rw [← length_value xs]

def columns (θ : MM.Kernels) (u : Square N K) (f : Fin k → Fin N) :=
  let a := Numeric.pack u.pending
  let b := measured u.pending
  let m := max b.value k
  let v := tabulate (Bound.given N) fun i => tabulate (Bound.given m) fun j =>
    Result.mk (if h : j.val < u.pending.length then (a.value ⟨_,h⟩).1 i else 0)
      (test1+3*fetch1+pass1)
  let w := tabulate (Bound.given m) fun i => tabulate (Bound.given m) fun j =>
    Result.mk (if h : i.val < u.pending.length ∧ j.val < k then
      (a.value ⟨_,h.1⟩).2 (f ⟨_,h.2⟩) else 0) (2*test1+4*fetch1+pass1)
  let c := thin θ.wide (Matrix.of v.value) (Matrix.of w.value)
  let r := tabulate (Bound.given k) fun j => tabulate (Bound.given N) fun i =>
    Result.mk (u.base i (f j) + c.value i (j.castLE (le_max_right b.value k)))
      (5*fetch1+arith1)
  Result.mk (Matrix.of r.value) (fields 2+2*callWith 1+a.cost+b.cost+test1+pass1+
    2*callWith 2+v.cost+w.cost+callWith 3+c.cost+callWith 2+r.cost+produce 1)

end Shuttle
end Wide

end
end FastLDMI.Blocking.Tree.Tier
