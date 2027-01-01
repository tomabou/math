import FastLDMI.Blocking.Pipe.Tree.PatchRate

/-! The common work array is overwritten in place on selected square blocks. A row handle always refers to the same mutable row. -/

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

def writeRow (f : Fin m → Fin N) (p : Fin m → K) (a : Fin N → K) :
    List (Fin m) → Result (Fin N → K)
  | [] => ⟨a,readNode 0+produce 1⟩
  | j::js =>
    let x := writeRow f p a js
    ⟨Function.update x.value (f j) (p j),
      readNode 2+callWith 4+x.cost+2*fetch1+store1+produce 1⟩

theorem row_read (e : MM.Schur.Chosen w₀ f)
    (p : Fin m → K) (a : Fin N → K) (l : List (Fin m)) (i : Fin m) :
    (writeRow f p a l).value (f i) = if i ∈ l then p i else a (f i) := by
  induction l with
  | nil => simp [writeRow]
  | cons j l ih =>
    by_cases u : i=j
    · subst j;simp [writeRow]
    simp [writeRow,u,Function.update_of_ne (e.injective.ne u),ih]

theorem row_off (e : MM.Schur.Chosen w₀ f)
    (p : Fin m → K) (a : Fin N → K) (l : List (Fin m)) (k : u ∉ mask w₀) :
    (writeRow f p a l).value u = a u := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have y : u ≠ f j := fun z => k (z.symm ▸ Needle.selected_mem e j)
    simp [writeRow,Function.update_of_ne y,ih]

theorem row_time (f : Fin m → Fin N)
    (p : Fin m → K) (a : Fin N → K) (l : List (Fin m)) :
    (writeRow f p a l).cost ≤ 20*l.length+5 := by
  induction l with
  | nil => simp only [writeRow,List.length_nil];scalar_charges
  | cons j l ih =>
    simp only [writeRow,List.length_cons]
    scalar_charges

end Patch

end
end FastLDMI.Blocking.Tree
