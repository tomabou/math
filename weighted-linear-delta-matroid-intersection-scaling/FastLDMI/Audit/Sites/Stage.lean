import FastLDMI.Audit.Sites.Allow
import FastLDMI.Arms.TJ.Loom.Weave

/-!
Compute the packed width and the entry list together. The fixed entry
header charge and the per-row part of `emitCost` pay for this traversal.
`stage` includes initialization of the local coordinate axis.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ
def prepare : List (Bundle V K) → Measured (List (TF.Entry V K) × ℕ)
  | [] => ⟨([],0),steps [.read,.jump]⟩
  | Z::N =>
    let y := prepare N
    ⟨(⟨Z.o.pivot,Z.o.api⟩::y.result.1,Z.o.api.width+1+y.result.2),
      y.time + steps [.read,.jump,.read,.read,.read,.write,.write,.add,.add,.jump,.write]⟩

def stage (N : List (Bundle V K)) :=
  let z := prepare N
  (⟨z.result,z.time+steps [.read,.jump,.read,.jump,.write,.read,.read,.write,.write,.write] +
    (z.result.2+1)*steps [.read,.jump,.read,.add,.read,.write,.write,.jump]⟩ :
    Measured (List (TF.Entry V K) × ℕ))

omit [Field K] in
theorem prepare_exact (N : List (Bundle V K)) :
    let U := Loom.flat (blocks N)
    prepare N = ⟨(U,TF.width U),TF.emitCost U + (blocks N).length*6⟩ := by
  induction N with
  | nil => rfl
  | cons X N ih =>
    simp only [blocks,Loom.flat,prepare,List.map_cons,List.length_cons,TF.width,TF.emitCost,
      steps,List.length_cons,List.length_nil] at ih ⊢
    rw [ih]
    dsimp only
    congr 1
    omega

omit [Field K] in
theorem stage_exact (N : List (Bundle V K)) :
    stage N =
      ⟨(Loom.flat (blocks N),TF.width (Loom.flat (blocks N))),Loom.mount (blocks N)⟩ := by
  unfold stage
  rw [prepare_exact]
  simp only [Loom.mount,TF.startCost,steps,List.length_cons,List.length_nil]
  congr 1
  omega

end FastLDMI.Audit.Sites
