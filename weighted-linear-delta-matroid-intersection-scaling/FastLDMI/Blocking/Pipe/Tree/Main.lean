import FastLDMI.Blocking.Pipe.Tree.Uniform

/-! Deterministic tree-terminal search on arbitrary finite input axes. -/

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

theorem uniform {ε : ℝ} (h : 0 < ε) : ∃ p c, Uniform p c ε := by
  obtain ⟨r,u⟩ := Format.fine h
  obtain ⟨z,C,L,e,v⟩ := Format.valid_exists u.1
  exact ⟨_,_,v.uniform (e.symm ▸ u : Format.suitable ε z.depth)⟩

end
end FastLDMI.Blocking.Tree
