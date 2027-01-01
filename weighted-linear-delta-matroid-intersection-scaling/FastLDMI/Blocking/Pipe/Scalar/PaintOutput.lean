import FastLDMI.Blocking.Pipe.Scalar.PaintAll

/-! Preservation of every coefficient invariant when loading a candidate circuit. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

open MM.Schur
namespace Power
variable {N q L M α β : ℕ} {θ : MM.Kernels} {ε σ τ ξ η : ℝ}

namespace Physical
variable {x : Physical N K} {A : Sq K N} {f : Fin k → Fin N}
    {Y : Sq K k} {mask₀ : Flags N}

open Arms.TF
open scoped Matrix
variable {E : Arms.TF.Engine (Fin N) K} {F : Book (Fin N) K m}
    {w : Fin N → K} {u : Fin N} {ys : List K}

theorem paint_represents (e : Arms.TF.Good E F c) (b : ℕ) (p : x.Represents A) :
    (paint x E b).value.Represents A := by
  let Q := Matrix.of fun i j => column F b j i
  have a : (paint x E b).value.coeff = x.coeff * Q := by
    simp only [paint,(paintRows_spec e b x.coeff).1]
    rfl
  have d : Matrix.of (paint x E b).value.table.value = Matrix.of x.table.value * Q := by
    ext i j
    have h : x.table.value i = x.table.base i + delta x.table.pending i := rfl
    rw [Matrix.mul_apply]
    change _ = x.table.value i ⬝ᵥ column F b j
    rw [h,add_dotProduct]
    simp only [paint,Matrix.of_apply,Buffer.value,(paintRows_spec e b x.table.base).1,
      paintPending_cell e]
  rw [Represents,a,d,p,Matrix.mul_assoc]

def Holds (x : Physical N K) (u : Fin N) (w : Fin N → K) :=
  ∀ i, x.coeff i u = w i

theorem paint_keep (e : Arms.TF.Good E F c) (h : u.val < b ∨ b+m ≤ u.val)
    (a : x.Holds u w) :
    (paint x E b).value.Holds u w := by
  intro i
  have g : ¬(b ≤ u.val ∧ u.val < b+m) := by omega
  simp [paint,(paintRows_spec e b x.coeff).1,column,g,dotProduct,mul_ite,a i]

theorem paint_install (e : Arms.TF.Good E F c) (i : Fin m) (r : u.val = b+i.val)
    (a : ∀ v, F.arm i v ≠ 0 → x.Holds v (fun j => if j = v then 1 else 0)) :
    (paint x E b).value.Holds u (F.arm i) := by
  intro j
  have g : b ≤ u.val ∧ u.val < b+m := by omega
  have d : (⟨u.val-b,by omega⟩ : Fin m) = i := Fin.ext (show u.val-b=i.val by omega)
  simp only [paint,(paintRows_spec e b x.coeff).1,Matrix.of_apply,column,dif_pos g,d,dotProduct]
  calc
    _ = ∑ v, (if j = v then 1 else 0) * F.arm i v := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases y : F.arm i v = 0
      · simp [y]
      rw [a v y j]
    _ = _ := by simp [ite_mul]

theorem Represents.real (p : x.Represents A) (a : x.Holds u w) (j : Fin N) :
    x.table.value j u = A j ⬝ᵥ w := by
  have z := congrArg (fun M : Sq K N => M j u) p
  simpa only [Matrix.of_apply,Matrix.mul_apply,a _,dotProduct] using z

end Physical

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
