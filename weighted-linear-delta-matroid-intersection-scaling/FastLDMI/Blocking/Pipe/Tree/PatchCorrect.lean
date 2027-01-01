import FastLDMI.Blocking.Pipe.Tree.PatchRun

/-! Correctness of local corrections is inherited from the physical pivot. The work array stays alternating and retains untouched sites. -/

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

def pure (z : Physical N K) (j : Fin N) :=
  z.Holds j (fun i => if i = j then 1 else 0)

theorem entry (p : z₀.Represents A) (j : pure z₀ v) (i : Fin N) :
    z₀.table.value i v = A i v := by
  rw [p.real j];simp [dotProduct]

def corrected (A : Sq K N) (p : Physical.Packet K N) :=
  MM.Schur.correction A p.index p.update.inverse

theorem value (r : z₀.Represents A)
    (y : Physical.Valid z₀ A b₀.index b₀.update)
    (h : pure z₀ v) (u : Fin N) :
    corrected A b₀ u v = A u v + delta b₀.update.terms u v := by
  have h' : pure (z₀.extend b₀.update) v := h
  have z := entry y.holds h' u
  rw [Physical.extend,Buffer.add_value,entry r h] at z
  exact z.symm

theorem agrees (a : Permit θ N q C) (e : S.Nonempty) (p : z₀.Represents A)
    (y : Physical.Valid z₀ A b₀.index b₀.update)
    (v : ∀ i ∈ S, pure z₀ i) (r : Arms.Agree A B S) :
    Arms.Agree (corrected A b₀) (run θ B b₀ S).value S := by
  intro i h j m
  rw [value p y (v j m),exact a e,if_pos (And.intro h m),r i h j m]

theorem stays (a : Permit θ N q C) (e : S.Nonempty) (p : Disjoint T S)
    (B : Sq K N) (b : Physical.Packet K N) :
    Arms.Agree B (run θ B b S).value T := by
  intro i h j _
  rw [exact a e,if_neg (show ¬ (i ∈ S ∧ j ∈ S) from fun u => disjoint_left.mp p h u.1)]

end Patch

end
end FastLDMI.Blocking.Tree
