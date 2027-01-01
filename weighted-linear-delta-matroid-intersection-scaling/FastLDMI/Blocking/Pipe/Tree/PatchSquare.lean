import FastLDMI.Blocking.Pipe.Tree.PatchWrite

/-! Outer traversal of the selected rows. Values at untouched addresses are preserved exactly. -/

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

def writeMatrix (f : Fin m → Fin N) (Y : Sq K m) (A : Sq K N)
    (s : List (Fin m)) : List (Fin m) → Result (Sq K N)
  | [] => ⟨A,readNode 0+produce 1⟩
  | i::is =>
    let q := writeMatrix f Y A s is
    let w := writeRow f (Y i) (q.value (f i)) s
    ⟨Matrix.of (Function.update (fun j => q.value j) (f i) w.value),
      readNode 2+callWith 5+q.cost+3*fetch1+callWith 4+w.cost+store1+produce 1⟩

theorem read_in (e : MM.Schur.Chosen w₀ f)
    (Y : Sq K m) (A : Sq K N) (l : List (Fin m)) (i j : Fin m) :
    (writeMatrix f Y A (List.finRange m) l).value (f i) (f j) =
      if i ∈ l then Y i j else A (f i) (f j) := by
  induction l with
  | nil => simp [writeMatrix]
  | cons k l ih =>
    by_cases u : i=k
    · subst k
      simp only [writeMatrix,Matrix.of_apply,Function.update_self,row_read e,List.mem_finRange,
        List.mem_cons,eq_self,true_or,if_true]
    simp only [writeMatrix,Matrix.of_apply,Function.update_of_ne (e.injective.ne u),
      List.mem_cons,u,false_or,ih]

theorem read_out (e : MM.Schur.Chosen w₀ f)
    (Y : Sq K m) (A : Sq K N) (l : List (Fin m))
    (h : u ∉ mask w₀ ∨ v ∉ mask w₀) :
    (writeMatrix f Y A (List.finRange m) l).value u v = A u v := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    by_cases r : u=f k
    · subst u
      have y := h.resolve_left (not_not.mpr (Needle.selected_mem e k))
      simp only [writeMatrix,Matrix.of_apply,Function.update_self,row_off e _ _ _ y,ih]
    simp only [writeMatrix,Matrix.of_apply,Function.update_of_ne r,ih]

end Patch

end
end FastLDMI.Blocking.Tree
