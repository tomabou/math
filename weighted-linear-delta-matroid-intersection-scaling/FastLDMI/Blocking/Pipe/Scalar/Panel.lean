import FastLDMI.Blocking.Pipe.Scalar.PermitProof

/-! The thin product of an m by k array and a k by k array is split into square panels. It pays one square multiplication per panel and one indexed copy per array entry. -/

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

def panelCell (A : Rect K m k) (u : ℕ) (i j : Fin k) :=
  if h : u*k+i.val < m then A ⟨u*k+i.val,h⟩ j else 0

def panel (A : Rect K m k) (u : ℕ) :=
  tabulate (Bound.given k) (fun i =>
    tabulate (Bound.given k) (fun j => Result.mk (panelCell A u i j)
      (2*arith1+test1+2*fetch1+pass1)))

theorem panel_eq (A : Rect K m k) (u : ℕ) :
    panel A u = ⟨panelCell A u,MM.loopCost k (MM.loopCost k 6)⟩ := by
  simp only [panel,MM.tabulate_uniform];rfl

def usePanel (s : MM.Seed) (A : Rect K m k) (B : Sq K k) (u : Fin (m/k+1)) :=
  let q := panel A u.val
  let c := s.run k q.value B
  Result.mk c.value (callWith 2+q.cost+callWith 4+c.cost+produce 1)

def atBlock (k : ℕ) (i : Fin m) : Fin (m/k+1) :=
  ⟨i.val/k,Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)⟩

def paste (Y : Fin (m/k+1) → MM.Mat K k k) :=
  tabulate (Bound.given m) (fun i => tabulate (Bound.given k) (fun j =>
    let l : Fin k := ⟨i.val%k,Nat.mod_lt _ (Nat.pos_of_ne_zero (by
      intro h;have := j.isLt;omega))⟩
    Result.mk (Y (atBlock k i) l j) (2*arith1+3*fetch1)))

def thin (s : MM.Seed) (A : Rect K m k) (B : Sq K k) : Result (Rect K m k) :=
  let y := tabulate (Bound.given (m/k+1)) (usePanel s A B)
  let d := paste y.value
  ⟨Matrix.of d.value,2*arith1+callWith 3+y.cost+callWith 1+d.cost+produce 1⟩

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
