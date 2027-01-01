import FastLDMI.Blocking.Pipe.Scalar.Ink

/-! The write applies one fixed linear combination in each output cell. Only the terminal circuit is executed. -/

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

def paintRow (E : Arms.TF.Engine (Fin N) K) (b : ℕ) (w : Fin N → K) : Result (Fin N → K) :=
  let r := E.eval w
  let y := ink w b r.result
  ⟨y.value,fetch1+callWith 2+r.time+callWith 3+y.cost+produce 1⟩

def column (F : Book (Fin N) K m) (b : ℕ) (u : Fin N) :=
  if h : b ≤ u.val ∧ u.val < b+m then F.arm ⟨u.val-b,by omega⟩
  else fun i => if i = u then 1 else 0

theorem paintRow_time (e : Arms.TF.Good E F c) (b : ℕ) (w : Fin N → K) :
    (paintRow E b w).cost ≤ (c+62)*(m+1) := by
  have z := ink_time w b (E.eval w).result
  rw [e.run,List.length_ofFn] at z
  have a := e.time w
  simp only [paintRow,e.run,add_mul]
  scalar_charges

theorem paintRow_cell (e : Arms.TF.Good E F c) (b : ℕ) (w : Fin N → K) (u : Fin N) :
    (paintRow E b w).value u = w ⬝ᵥ column F b u := by
  simp only [paintRow,e.run,column]
  split
  · rename_i h
    have k : u.val - b < (List.ofFn fun i => w ⬝ᵥ F.arm i).length :=
      by rw [List.length_ofFn];omega
    rw [ink_at k (by omega),List.getElem_ofFn]
  · rename_i h
    rw [ink_keep (by rw [List.length_ofFn];omega)]
    simp [dotProduct,mul_ite]

end Physical

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
