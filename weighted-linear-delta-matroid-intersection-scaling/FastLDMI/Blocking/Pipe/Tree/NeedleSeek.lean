import FastLDMI.Blocking.Pipe.Tree.NeedleRow

/-! Select the first nonzero column after explicitly complementing the projector entry by entry. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels} {u v : Fin N} {A B : Sq K N} {S P T R U H : Finset (Fin N)}

namespace Needle
variable {f : Fin k → Fin N} {Y Z : Sq K k} {a₀ b₀ : Fin k → K} {p₀ : Fin N → K}

def seek (Y : Sq K k) : Result (Fin k → K) :=
  let w := Activation.lane k true
  let q := across Y w.value w.value
  let b := tabulate (Bound.given k) fun i =>
    Result.mk (q.value.elim 0 (Y i)) (readNode 1+2*fetch1+pass1)
  ⟨b.value,callWith 2+w.cost+callWith 3+q.cost+callWith 2+b.cost+produce 1⟩

theorem seek_result (h : ∃ i j, Y i j ≠ 0) :
    ∃ j, (seek Y).value = Yᵀ j ∧ ∃ i, Y i j ≠ 0 := by
  obtain ⟨u,v,_⟩ := across_spec Y (List.finRange k) (List.finRange k)
  cases e : (across Y (List.finRange k) (List.finRange k)).value with
  | none =>
    obtain ⟨i,j,d⟩ := h
    exact (d (u e i (List.mem_finRange i) j (List.mem_finRange j))).elim
  | some j =>
    refine ⟨j,?_,v j e⟩
    simp only [seek,Activation.lane,if_true,e,MM.tabulate_uniform]
    rfl

theorem seek_time (Y : Sq K k) :
    (seek Y).cost ≤ 18*k*k + 50*k + 60 := by
  have y := (across_spec Y (Activation.lane k true).value (Activation.lane k true).value).2.2
  rw [Activation.lane_length,add_mul, mul_assoc] at y
  simp only [seek,MM.tabulate_uniform,MM.loopCost,Activation.lane_time]
  ring_nf at y ⊢
  scalar_charges

def negate (Y : Sq K k) :=
  let m := tabulate (Bound.given k) fun i =>
    tabulate (Bound.given k) fun j =>
      Result.mk ((if i=j then 1 else 0)-Y i j) (2*fetch1+test1+pass1+arith1)
  Result.mk (Matrix.of m.value) (callWith 1 + m.cost + produce 1)

theorem negate_eq (Y : Sq K k) :
    negate Y = ⟨1-Y,9+6*k+8*k*k⟩ := by
  simp only [negate,MM.tabulate_uniform,MM.loopCost,Result.mk.injEq,Matrix.one_apply]
  constructor
  · ext i j;simp [Matrix.one_apply]
  ring_nf
  scalar_charges

end Needle

end
end FastLDMI.Blocking.Tree
