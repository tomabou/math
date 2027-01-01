import FastLDMI.DTree.Weight
import FastLDMI.Arms.Finish.Flush

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Updating the stack of pending rank-two corrections

All pending columns are stored explicitly, hence each new value of a
column requires just one dot product. The row of the base matrix is
similarly written once. Congruence distributes over all corrections.
-/

open Arms.Finish Arms.Dag Blocking MM
namespace Batch

variable {A Z : Mat V K} {r₀ : I → V} {u : I → K} {p : Pack V K} {b : ℕ}
  {s : Finset V}


def scalePatch (i : V) (r : I → V) (u : I → K) (x : Patch V K) : Patch V K :=
  ⟨mixedCol i r u x.first,mixedCol i r u x.second,x.scale⟩

def scaled (i : V) (r : I → V) (u : I → K) (p : Pack V K) : Pack V K :=
  ⟨mixed i r u p.base,p.mask,p.patches.map (scalePatch i r u),p.count⟩

def denote (A : Mat V K) (l : List (Patch V K)) : Matrix V V K :=
  Matrix.of fun i j => (entry A i j l).value

omit [DecidableEq V] [Fintype V] in
theorem denote_cons (A : Mat V K) (l : List (Patch V K)) (x : Patch V K) :
    denote A (x :: l) = denote A l + x.scale •
      (vecMulVec x.second x.first - vecMulVec x.first x.second) := by
  ext i j
  simp only [denote,of_apply,entry,add_apply,smul_apply,sub_apply,vecMulVec_apply,smul_eq_mul]
  rw [mul_comm x.scale]

omit [DecidableEq I] in
theorem denote_map (A : Mat V K) (l : List (Patch V K)) (i : V) (r : I → V) (u : I → K) :
    denote (mixed i r u A) (l.map (scalePatch i r u)) =
      mix i r u * denote A l * (mix i r u)ᵀ := by
  induction l with
  | nil => rfl
  | cons x l h =>
    rw [List.map_cons,denote_cons,denote_cons,h,Matrix.mul_add,Matrix.add_mul,
      Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul,
      mul_vecMulVec,mul_vecMulVec,vecMulVec_mul,vecMulVec_mul]
    simp only [vecMul_transpose,mix_vec,scalePatch]

omit [DecidableEq I] in
theorem current_scaled (i : V) (r : I → V) (u : I → K) (p : Pack V K) :
    (scaled i r u p).current = mixed i r u p.current :=
  by
    funext x y
    exact congrArg (fun M => M x y) (denote_map p.base p.patches i r u)

omit [DecidableEq I] in
theorem scaled_ready (g : Arms.Finish.Ready p s b) (n : i ∈ s) (m : ∀ j, r₀ j ∈ s) (u : I → K) :
    Arms.Finish.Ready (scaled i r₀ u p) s b := by
  have x : i ∉ p.mask := fun k => disjoint_left.mp g.free k n
  have y : ∀ j, r₀ j ∉ p.mask := fun j k => disjoint_left.mp g.free k (m j)
  refine ⟨⟨mixed_alt g.base _ _ _,?_,?_,?_,?_,g.free⟩,?_⟩
  · rw [current_scaled]; exact mixed_alt g.now _ _ _
  · rw [current_scaled]; exact mixed_pivot g.pivot x y _
  · simp [scaled,g.count]
  · simp [scaled,g.size]
  simp [scaled,g.short]

end Batch

end
end FastLDMI.DTree
