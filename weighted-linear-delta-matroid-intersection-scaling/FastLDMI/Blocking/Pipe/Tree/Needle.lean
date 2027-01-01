import FastLDMI.Blocking.Route.Order
import FastLDMI.Blocking.TreeTask
import FastLDMI.Blocking.Pipe.Series.MajorBill
import FastLDMI.Arms.DNS.Main
import FastLDMI.Arms.Restore.Deterministic
import FastLDMI.Arms.Finish.Main
import FastLDMI.Arms.Query

/-! A rank-one perturbation imposes the additional hyperplane equation even in characteristic two. -/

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

def constrained (Y : Sq K k) (a : Fin k → K) : Sq K k :=
  Y + Matrix.vecMulVec a a

theorem apply_matrix (Y : Sq K k) (a b : Fin k → K) :
    constrained Y a *ᵥ b = Y *ᵥ b + (a ⬝ᵥ b) • a := by
  rw [constrained,Matrix.add_mulVec,Matrix.vecMulVec_mulVec]
  congr 1
  funext i
  change a i * _ = _ * a i
  rw [mul_comm];rfl

theorem constrained_kernel (e : Alt Y) :
    constrained Y a₀ *ᵥ b₀ = 0 ↔ Y *ᵥ b₀ = 0 ∧ a₀ ⬝ᵥ b₀ = 0 := by
  rw [apply_matrix]
  refine ⟨fun y => ?_,fun ⟨u,v⟩ => by rw [v,zero_smul,u,add_zero]⟩
  have z := congrArg (fun v => b₀ ⬝ᵥ v) y
  simp only [dotProduct_add,Star.alternating e,dotProduct_smul,smul_eq_mul,dotProduct_zero,
    dotProduct_comm b₀ a₀,zero_add] at z
  have r := (mul_eq_zero.mp z).elim id id
  rw [r,zero_smul,add_zero] at y
  exact ⟨y,r⟩

theorem out_of_range (Z : Sq K k)
    (p : Y *ᵥ b₀ = 0) (u : b₀ ≠ 0) :
    ∃ i j, (1 - Z * Y) i j ≠ 0 := by
  by_contra! h
  have a : 1-Z*Y=0 := Matrix.ext h
  apply u
  have t := congrArg (fun A : Sq K k => A *ᵥ b₀) ((sub_eq_zero.mp a).symm)
  simpa only [Matrix.one_mulVec,← Matrix.mulVec_mulVec,p,Matrix.mulVec_zero] using t.symm

theorem residual_zero (e : MM.Schur.Profile Y Z) (i : Fin k) :
    Y *ᵥ (1-Z*Y)ᵀ i = 0 := by
  have y : Y * (1 - Z * Y) = 0 := by
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc]
    exact e.done
  exact funext fun j => congrArg (fun A : Sq K k => A j i) y

end Needle

end
end FastLDMI.Blocking.Tree
