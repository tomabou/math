import FastLDMI.Blocking.Pipe.Scalar.Recompute

/-! Single refresh price with a telescoping account on the pages. One invocation pays only a logarithmic overhead per slab besides the persistent cursor decreases. -/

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

def fee (t steps ℓ n : ℕ) :=
  9100000*(t*steps)*ℓ*(Nat.log 2 (n+1)+1)

theorem overhead (g : w.Price t δ r) (v : 0 < ℓ) :
    (visitFee t w.steps w.table.group n N + 24*(w.table.group*n))*ℓ +
      (60+N*4+ℓ*4+ℓ*5)*(w.table.group*n) ≤
    fee t w.steps ℓ n*(w.table.group*n) := by
  have a := g.available ⟨0,v⟩ ∅
  have h : N+1 ≤ 2*(t*w.steps) := a.work
  have b := w.layout.covers
  have s : n ≤ N := (Nat.le_mul_of_pos_right n v).trans b.le
  have z : ℓ ≤ N := (Nat.le_mul_of_pos_left ℓ w.layout.positive).trans b.le
  have e : (180+n*20+N*16+24)*ℓ+(60+N*4+ℓ*4+ℓ*5) ≤ 100000*(t*w.steps)*ℓ := by
    have x := Nat.mul_le_mul_right ℓ (show 180+n*20+N*16+24 ≤ 500*(t*w.steps) by omega)
    have y := Nat.le_mul_of_pos_right (t*w.steps) v
    rw [Nat.mul_assoc 500, Nat.mul_assoc 100000] at *
    omega
  have k := Nat.mul_le_mul_right (w.table.group*n) e
  unfold visitFee Inquiry.term fee
  ring_nf at k ⊢
  omega

theorem recompute_time (e : w.Cover P S R z₀) (g : w.Price t δ r)
    (d : w.Good P S R) (v : 0 < ℓ) :
    (w.recompute P S z₀).cost*(w.table.group*n) +
      total t w.steps (w.recompute P S z₀).value.page ≤
    fee t w.steps ℓ n*(w.table.group*n) + total t w.steps z₀ :=
  (recompute_raw e g d).trans (Nat.add_le_add_right (overhead g v) _)

end Screen

end Mosaic

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
