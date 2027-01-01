import FastLDMI.Blocking.Pipe.Scalar.Panel

/-! The reconstruction reads a unique row of its square product. Zero padding affects no output cell. -/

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

theorem unroll (i : Fin m) : i.val/k*k+i.val%k = i.val := by
  rw [Nat.mul_comm,Nat.div_add_mod]

theorem panel_at (A : Rect K m k) (i : Fin m) (h : 0 < k) (j : Fin k) :
    panelCell A (atBlock k i).val ⟨i.val%k,Nat.mod_lt _ h⟩ j = A i j := by
  simp only [panelCell,atBlock]
  rw [dif_pos (lt_of_eq_of_lt (unroll i) i.isLt)]
  exact congrArg (fun x => A x j) (Fin.ext (unroll i))

def panelFee (s : MM.Seed) (K : Type) [Field K] (k : ℕ) :=
  callWith 2+MM.loopCost k (MM.loopCost k 6)+callWith 4+s.work K k k k k+produce 1

theorem usePanel_eq (a : MM.Schur.Good s) (h : 0 < k) (A : Rect K m k)
    (B : Sq K k) (i : Fin (m/k+1)) :
    usePanel s A B i = ⟨MM.product (panelCell A i.val) B,panelFee s K k⟩ := by
  have e := a h le_rfl le_rfl le_rfl (Matrix.of (panelCell A i.val)) B
  simp only [usePanel,panel_eq,Result.mk.injEq]
  constructor
  · funext i j
    exact congrArg (fun M : Sq K k => M i j) e
  simp only [panelFee,MM.Seed.run_eq]

def thinFee (s : MM.Seed) (K : Type) [Field K] (m k : ℕ) :=
  2*arith1+callWith 3+MM.loopCost (m/k+1) (panelFee s K k)+
    callWith 1+MM.loopCost m (MM.loopCost k 5)+produce 1

theorem thin_eq (a : MM.Schur.Good s) (h : 0 < k) (A : Rect K m k) (B : Sq K k) :
    thin s A B = ⟨A*B,thinFee s K m k⟩ := by
  have e : usePanel s A B = fun i =>
      Result.mk (MM.product (panelCell A i.val) B) (panelFee s K k) :=
    funext (usePanel_eq a h _ _)
  simp only [thin,paste,e,MM.tabulate_uniform]
  rw [Result.mk.injEq]
  refine ⟨?_,rfl⟩
  apply Matrix.ext
  intro i j
  simp only [Matrix.of_apply,MM.product,Matrix.mul_apply,panel_at A i h]

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
