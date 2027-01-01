import FastLDMI.Blocking.Pipe.Scalar.PaintPending

/-! Repeated row application to the base, the current right factors and the coefficient table. -/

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

def paintRows (E : Arms.TF.Engine (Fin N) K) (b : ℕ) (U : Fin N → Fin N → K) :=
  tabulate (Bound.given N) fun i =>
    let v := paintRow E b (U i)
    Result.mk v.value (fetch1+callWith 3+v.cost+produce 1)

def paint (x : Physical N K) (E : Arms.TF.Engine (Fin N) K) (b : ℕ) : Result (Physical N K) :=
  let y := paintRows E b x.table.base
  let z := paintRows E b x.coeff
  let r := paintPending E b x.table.pending
  ⟨⟨⟨y.value,r.value⟩,Matrix.of z.value⟩,2*fields 2+3*callWith 3+y.cost+z.cost+r.cost+
    2*produce 2⟩

theorem paintRows_spec (e : Arms.TF.Good E F c) (b : ℕ) (U : Fin N → Fin N → K) :
    (paintRows E b U).value = (fun i j => U i ⬝ᵥ column F b j) ∧
    (paintRows E b U).cost ≤ MM.loopCost N ((c+80)*(m+1)) := by
  have h (i : Fin N) :
      fetch1+callWith 3+(paintRow E b (U i)).cost+produce 1 ≤ (c+80)*(m+1) := by
    have g := paintRow_time e b (U i)
    simp only [add_mul] at g ⊢
    scalar_charges
  unfold paintRows
  refine (MM.tabulate_spec _ _ h).imp_left ?_
  intro x
  rw [x]
  funext i j
  exact paintRow_cell e _ _ _

theorem paint_length (x : Physical N K) (E : Arms.TF.Engine (Fin N) K) (b : ℕ) :
    (paint x E b).value.table.pending.length = x.table.pending.length :=
  paintPending_count E b x.table.pending

theorem paint_time (e : Arms.TF.Good E F c) (b : ℕ) (x : Physical N K)
    (h : x.table.pending.length ≤ N) :
    (paint x E b).cost ≤ (N+1)*((3*c+350)*(m+1)) := by
  have a := (paintRows_spec e b x.table.base).2
  have v := (paintRows_spec e b x.coeff).2
  have y := (paintPending_time e b x.table.pending).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _)
  simp only [paint,MM.loopCost,mul_add,add_mul,fields,fetch1,callWith,produce,pass1,
    store1,sendArgs,returnArgs] at a v ⊢
  ring_nf at a v y ⊢
  omega

end Physical

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
