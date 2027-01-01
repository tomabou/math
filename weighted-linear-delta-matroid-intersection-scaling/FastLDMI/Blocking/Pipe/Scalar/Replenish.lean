import FastLDMI.Blocking.Pipe.Scalar.MakePages

/-! The physical reload scans all page entries. A pointwise decomposition of the persistent account will charge only the fresh subset, independently of its distribution. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

open Activation Pointer
namespace Mosaic
variable {N ℓ steps group width height : ℕ}
  {i' j' : Fin N} {row col : Fin n} {lane : Fin ℓ}
  {P R S T H Z : Finset (Fin N)}
  {M : Table N K} {p q χ : CursorMap n}

variable {l : Layout n ℓ N} {D : Finset (Fin ℓ)}

variable {k₀ k₁ : Keys n} {w : Screen n ℓ N V W K}

namespace Screen

variable {x₀ : Pulse n}

variable {Y₀ Y₁ : State n ℓ N} {z₀ z₁ : Pages n ℓ}

def replenish (l : Layout n ℓ N) (steps : ℕ) (H : Finset (Fin N)) (b : Pages n ℓ) :=
  tabulate (Bound.given ℓ) fun j =>
    let y := newPage l steps H j (b j)
    Result.mk y.value (fetch1+callWith 5+y.cost+produce 1)

theorem replenish_eq (l : Layout n ℓ N) (steps : ℕ) (H : Finset (Fin N)) (b : Pages n ℓ) :
    replenish l steps H b = ⟨reload l steps H b,3+ℓ*(49+n*18)⟩ := by
  simp only [replenish,newPage_eq]
  rw [MM.tabulate_uniform (Bound.given ℓ) (fun i => reset l steps H i (b i))]
  simp only [reload,Result.mk.injEq,true_and,MM.loopCost]
  refine ⟨rfl,?_⟩
  apply congrArg (3 + ·)
  apply congrArg (ℓ * ·)
  scalar_charges

def coin (t steps : ℕ) (b : Keys n) (i : Fin n) :=
  24300000*(t*steps)*(b.here i + if b.here i ≠ 0 then n else 0) +
  376000*t*Inquiry.stock steps b.here b.far i*n

theorem split_coin (b : Keys n) : charge t steps b = ∑ i, coin t steps b i := by
  unfold charge Inquiry.balance Inquiry.nearMass Inquiry.farMass Activation.volume coin
  rw [sum_add_distrib,←mul_sum,←sum_mul,←mul_sum,sum_add_distrib,
    set_cost univ (fun i => b.here i ≠ 0) n]

def allowance (t steps n : ℕ) := 50000000*(t*steps)*n

theorem blank_coin (i : Fin n) : coin t steps (blank n steps) i ≤ allowance t steps n := by
  have y := Nat.mul_le_mul_left (24300000*(t*steps)) i.isLt.le
  simp only [coin,Inquiry.stock,blank,ite_self,allowance]
  split <;> ring_nf at y ⊢ <;> omega

end Screen

end Mosaic

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
