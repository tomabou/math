import FastLDMI.Blocking.Pipe.Tier.Clip

/-! Linear cost for computing the charged support and the small pivot. -/

namespace FastLDMI.Blocking.Tree.Tier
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

variable {s : Latch (Fin N)} {W X Y Q : Finset (Fin N)}
  {D E : Sq K N} {x₀ x₁ x₂ : Physical N K}

namespace Latch
variable (s : Latch (Fin N)) (Q : Finset (Fin N))

theorem scatter_cost (is : List (Fin N)) :
    (scatter s Q is).cost ≤ 70 * is.length + 4*N + 40 := by
  induction is with
  | nil =>
    have e := writeSet_time (N:=N) []
    simp only [List.length_nil,scatter] at e ⊢
    scalar_charges
  | cons i is ih =>
    simp only [scatter,List.length_cons]
    split <;> split <;> scalar_charges

def clip :=
  let y := scatter s Q (List.finRange N)
  let m := subtract Q y.value.1
  Result.mk (m.value,y.value.2)
    (arith1+2*N+callWith 3+y.cost+fields 2+callWith 2+m.cost+produce 2)

theorem clip_value :
    (s.clip Q).value = (s.trim Q,(s.fees Q).card) := by
  have e : (List.finRange N).toFinset = univ := by ext;simp
  simp only [clip,scatter_eq _ _ _ (List.nodup_finRange _),e,univ_inter,subtract_eq]
  rfl

theorem clip_time : (s.clip Q).cost ≤ 100*(N+1) := by
  have t := s.scatter_cost Q (List.finRange N)
  simp only [List.length_finRange] at t
  simp only [clip,subtract_eq]
  scalar_charges

end Latch

end
end FastLDMI.Blocking.Tree.Tier
