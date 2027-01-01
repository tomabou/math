import FastLDMI.Blocking.Pipe.Scalar.PivotFactors

/-! Correctness of the buffered Schur updates, including the ordered rank-one factor list and its physical principal pivot interpretation. -/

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

structure Valid (x : Physical N K) (A : Sq K N) (f : Fin k → Fin N)
    (b : Update K N k) : Prop where
  inv : b.inverse * MM.Schur.core A f = 1
  left : b.left = outerLeft A f*b.inverse
  right : b.right = outerRight A f*x.coeff
  terms : b.terms = bundle b.left b.right
  holds : (x.extend b).Represents (correction A f b.inverse)

variable {b₀ : Update K N k}

theorem action_valid (h : x.Represents A) (v : x.Own f) (a : MM.Schur.Chosen mask₀ f)
    (e : 0 < k) (y : MM.Schur.Good s) (d : Reg A (MM.Schur.mask mask₀)) :
    Valid x A f (action s x f).value := by
  rw [action_value y e]
  refine ⟨?_,?_,h.right,rfl,h.extend v _⟩
  · rw [←h.core v]
    exact h.inverse v a y d
  simp only [build,h.left v]

theorem Valid.swap (v : Valid x A f b₀) (a : MM.Schur.Chosen mask₀ f) :
    Pivot A (MM.Schur.mask mask₀) (correction A f b₀.inverse) :=
  a.pivot v.inv

theorem Valid.count (v : Valid x A f b₀) : b₀.terms.length = k := by
  rw [v.terms,bundle_len]

theorem Valid.left_self (v : Valid x A f b₀) (a : MM.Schur.Chosen mask₀ f)
    (i j : Fin k) : b₀.left (f i) j =
      (1 : Sq K k) i j + b₀.inverse i j := by
  have t := Matrix.mul_eq_one_comm.mp v.inv
  rw [v.left,outerLeft,Matrix.add_mul,Matrix.add_apply,selector_hit a]
  congr 1
  rw [mul_selector]
  exact congrArg (fun M : Sq K k => M i j) t

end Physical

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
