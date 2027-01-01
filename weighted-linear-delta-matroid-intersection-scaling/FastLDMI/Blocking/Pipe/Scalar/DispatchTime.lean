import FastLDMI.Blocking.Pipe.Scalar.Dispatch

/-! Separate the two actual survey charges from the local replay cost and the speculative budget. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

namespace Activation
variable {U F S D T R J H : Finset (Fin n)} {u v y z : Fin n}
  {p q f w b h e : CursorMap n} {links : Fin n → Option (Fin n)}

variable {r₀ r₁ : Refund n}

variable [LinearOrder I] [Fintype I] {A : Readout n I K} {a₀ a₁ : Find n}

variable {x₀ x₁ x₂ : Pulse n} {χ θ δ₀ : CursorMap n} {L : Finset (Fin n)}

open Pointer
variable {N : ℕ}

namespace Inquiry

variable {ω₀ : Inquiry n N V W K}

def scale (G n r : ℕ) := (G+1)*(n+1)*(r+1)
def exposure (r : ℕ) (x : Pulse n) := unitPrice r*volume univ x.pos

theorem span_le : spanCost r n ≤ 420*scale G n r := by
  unfold spanCost unitPrice scale
  ring_nf;omega

theorem slab_le : n+1 ≤ scale G n r :=
  (Nat.le_mul_of_pos_left _ (Nat.succ_pos G)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos r))

theorem early_time (y : Inquiry n N V W K) (a : Below x₀.pos)
    (d : x₀.ask.Nonempty) (h : A.shallow r) :
    (y.early A x₀ x₀.ask.card).cost + exposure r (y.early A x₀ x₀.ask.card).value ≤
      8400*scale y.table.group n r +
      (y.fresh (forecast A x₀.live x₀.ask x₀.pos y.table.group x₀.ask.card).value).cost +
      exposure r x₀ := by
  let q := forecast A x₀.live x₀.ask x₀.pos y.table.group x₀.ask.card
  have v := replay_time (L:=x₀.ask) (D:=q.value) (θ:=(y.fresh q.value).value) (x₀:=x₀) h
  have l : q.cost ≤ 7900*scale y.table.group n r := by
    refine le_trans (forecast_time a d h) (le_of_eq ?_)
    unfold scale;ring
  have b := span_le (r:=r) (n:=n) (G:=y.table.group)
  have e := slab_le (r:=r) (n:=n) (G:=y.table.group)
  unfold q at v l
  simp only [early,exposure]
  scalar_charges

theorem late_time (y : Inquiry n N V W K) (h : A.shallow r) :
    (y.late A x₀).cost + exposure r (y.late A x₀).value ≤
      510*scale y.table.group n r + (y.fresh (urgent x₀)).cost + exposure r x₀ := by
  have v := replay_time (L:=urgent x₀) (D:=urgent x₀)
    (θ:=(y.fresh (urgent x₀)).value) (x₀:=x₀) h
  have b := span_le (r:=r) (n:=n) (G:=y.table.group)
  have e := slab_le (r:=r) (n:=n) (G:=y.table.group)
  simp only [late,mandatory_eq,exposure]
  scalar_charges

end Inquiry

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
