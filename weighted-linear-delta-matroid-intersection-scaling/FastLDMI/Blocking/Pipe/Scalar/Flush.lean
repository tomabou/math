import FastLDMI.Blocking.Pipe.Scalar.FactorTime

/-! Drain a square pending buffer through one rectangular multiplication with the actual inner dimension. A cap of twice the side handles a batch crossing the threshold. -/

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

variable {u u' : Square m K} {ys : List (RankOne (Fin m) (Fin m) K)}

def flush (θ : MM.Kernels) (u : Square m K) : Result (Square m K) :=
  let p := pack u.pending
  let a := leftFactor (id : Fin m → Fin m) p.value
  let b := rightFactor (id : Fin m → Fin m) p.value
  let y := θ.menu.run (2*m) a.value b.value
  let z := combine (id : Fin m → Fin m) (id : Fin m → Fin m) u.base y.value
  ⟨⟨z.value,[]⟩,fields 2+callWith 1+p.cost+2*callWith 2+a.cost+b.cost+
    fetch1+arith1+callWith 4+y.cost+callWith 4+z.cost+produce 2⟩

def packedLeft (u : Square m K) : Rect K m u.pending.length :=
  Matrix.of fun i k => (u.pending.get k).1 i

def packedRight (u : Square m K) : Rect K u.pending.length m :=
  Matrix.of fun k j => (u.pending.get k).2 j

theorem flush_value (v : Permit θ N q C) (e : 0 < m) (y : u.pending.length ≤ 2*m) :
    (flush θ u).value = ⟨u.value,[]⟩ := by
  have g := v.block (by omega : 0 < 2*m) (by omega) (by omega) y (packedLeft u) (packedRight u)
  simp only [flush,pack_value,leftFactor,rightFactor,combine,MM.tabulate_uniform]
  congr 1
  funext i j
  rw [Buffer.value,delta_eq]
  exact congrArg (u.base i j + ·) (congrArg (fun z : Sq K m => z i j) g)

theorem flush_access (v : Permit θ N q C) (e : 0 < m) (y : u.pending.length ≤ 2*m) :
    (flush θ u).value.value = u.value := by
  rw [flush_value v e y]
  funext i j
  exact add_zero _

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
