import FastLDMI.Blocking.Pipe.Tree.PatchCorrect

/-! Replacing the square on one subset by the exact alternating principal block preserves alternation globally. -/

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

namespace Patch
variable {f : Fin m → Fin N} {u₀ : Square m K} {xs : List (Physical.Stroke N K)}
  {w₀ : Flags N} {z₀ : Physical N K} {b₀ : Physical.Packet K N}

theorem alternating (a : Permit θ N q C) (e : S.Nonempty) (c : Alt A) (b : Alt B)
    (r : Arms.Agree A (run θ B b₀ S).value S) :
    Alt (run θ B b₀ S).value := by
  constructor
  · intro i
    by_cases y : i ∈ S
    · rw [←r i y i y,c.diag]
    rw [exact a e,if_neg (fun u => y u.1),b.diag]
  intro i j
  by_cases y : i ∈ S ∧ j ∈ S
  · rw [←r i y.1 j y.2,←r j y.2 i y.1,c.skew]
  rw [exact a e,exact a e,if_neg y,if_neg (fun u => y u.symm),b.skew]

end Patch

end
end FastLDMI.Blocking.Tree
