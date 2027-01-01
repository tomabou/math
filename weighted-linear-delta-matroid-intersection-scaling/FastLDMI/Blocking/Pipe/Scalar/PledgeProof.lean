import FastLDMI.Blocking.Pipe.Scalar.Pledge

/-! The total initial account strictly bounds recursive awards. Each successful step charges exactly one toll and all cursor decreases to the same account. -/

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

variable {choice other : Option (Fin n)} {offer : Bid n}

variable {α₀ α₁ : Sweep n}

variable {β₀ β₁ β₂ : Plan n}

theorem reduced (v : Tentative A F U p C β₀) (a : Finished A F U m β₀ α₀)
    (g : α₀.pick = some u) (d : volume univ β₀.h < (k+1)*(m*n)) :
    volume univ (promote β₀ α₀ u).value.h < k*(m*n) := by
  have t := (promoted v a g).2.total
  have y := a.winner g univ
  rw [if_pos (mem_univ u)] at y
  have j : m*volume univ α₀.pos ≤ m*volume univ β₀.b :=
    Nat.mul_le_mul_left _ (sum_le_sum (fun i _ => (a.atIndex i).lower))
  rw [Nat.succ_mul] at d
  omega

theorem buy_ok (v : Tentative A F U p C β₀) (d : volume univ β₀.h < k*(m*n)) :
    Pledge A F U p C m k β₀ (buy A F U m k β₀).value := by
  induction k generalizing β₀ with
  | zero => simp at d
  | succ k ih =>
    have a := trial_ok (m:=m) v
    simp only [buy]
    cases g : (trial A F U m β₀).value.pick with
    | none => exact settled v a g
    | some u => exact pledge_more v a g (ih (promoted v a g).1 (reduced v a g d))

theorem trial_time (g : A.shallow r) :
    (trial A F U m β₀).cost + unitPrice r*volume univ (trial A F U m β₀).value.pos ≤
      spanCost r n + 64*(n+1) + unitPrice r*volume univ β₀.b := by
  have t := sweep_time (F:=F \ β₀.D) (U:=U \ β₀.D) (m:=m) (p:=β₀.b) (h:=β₀.h) g
  simp only [trial,erase_eq];scalar_charges

theorem promote_time : (promote β₀ α₀ u).cost ≤ 140*(n+1) := by
  have t := refund_time (links:=α₀.links) (h:=β₀.h) (p:=α₀.spent) (f:=α₀.out)
  simp only [promote];scalar_charges

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
