import FastLDMI.Blocking.Pipe.Scalar.ProbeBounds

/-! A padded square array holds the physical matrix applied to an explicit table of candidate vectors. Columns corresponding to pivot coordinates must carry their own coordinate vectors. -/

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

abbrev Square (N : ℕ) (K : Type) := Buffer (Fin N) (Fin N) K

structure Physical (N : ℕ) (K : Type) where
  table : Square N K
  coeff : Sq K N

namespace Physical
variable {x : Physical N K} {A : Sq K N} {f : Fin k → Fin N}

def Represents (x : Physical N K) (A : Sq K N) :=
  Matrix.of x.table.value = A*x.coeff

def Own (x : Physical N K) (f : Fin k → Fin N) :=
  ∀ i j, x.coeff i (f j) = if i = f j then 1 else 0

theorem Represents.column (h : x.Represents A) (e : x.Own f) (i : Fin N) (j : Fin k) :
    x.table.value i (f j) = A i (f j) := by
  have w := congrArg (fun M : Sq K N => M i (f j)) h
  simpa only [Matrix.of_apply,Matrix.mul_apply,e _ _,mul_ite,mul_zero,mul_one,
    Finset.sum_ite_eq',Finset.mem_univ,if_true] using w

def coreAt (x : Physical N K) (f : Fin k → Fin N) : Sq K k :=
  Matrix.of fun i j => x.table.value (f i) (f j)

def leftAt (x : Physical N K) (f : Fin k → Fin N) : Rect K N k :=
  Matrix.of fun i j => x.table.value i (f j) + if i = f j then 1 else 0

def rightAt (x : Physical N K) (f : Fin k → Fin N) : Rect K k N :=
  Matrix.of fun i j => x.coeff (f i) j - x.table.value (f i) j

theorem Represents.core (h : x.Represents A) (e : x.Own f) :
    x.coreAt f = MM.Schur.core A f := by
  ext i j
  exact h.column e _ _

theorem Represents.left (h : x.Represents A) (e : x.Own f) :
    x.leftAt f = outerLeft A f := by
  rw [outerLeft,mul_selector]
  ext i j
  simp [leftAt,selector,h.column e]

theorem Represents.right (h : x.Represents A) :
    x.rightAt f = outerRight A f * x.coeff := by
  rw [outerRight,Matrix.sub_mul,Matrix.mul_assoc,←h,selectorT_mul,selectorT_mul]
  rfl

end Physical

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
