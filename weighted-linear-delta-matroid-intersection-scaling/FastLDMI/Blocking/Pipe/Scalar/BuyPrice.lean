import FastLDMI.Blocking.Pipe.Scalar.TrialPrice

/-! The sum of the charged work of all the speculative sweeps is linear in the number of passes times the slab width and diagonal read cost. -/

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

theorem more_time (g : A.shallow r) (v : Tentative A F U p C β₀)
    (d : (trial A F U m β₀).value.pick = some u) :
    m*(test1+arith1+callWith 5+(trial A F U m β₀).cost+fetch1+test1+
       callWith 3+(promote β₀ (trial A F U m β₀).value u).cost+callWith 6+t+produce 1) +
      unitPrice r*volume univ (promote β₀ (trial A F U m β₀).value u).value.h ≤
    m*buyPrice r n + unitPrice r*volume univ β₀.h + m*t := by
  have a := trial_ok (m:=m) v
  have w := absorbed g v (promoted v a d).2.total.ge
  have b : (test1+arith1+callWith 5+(trial A F U m β₀).cost+fetch1+test1+
       callWith 3+(promote β₀ (trial A F U m β₀).value u).cost+callWith 6+t+produce 1) ≤
       (trial A F U m β₀).cost + 220*(n+1) + t := by
    have := promote_time (β₀:=β₀) (α₀:=(trial A F U m β₀).value) (u:=u)
    scalar_charges
  refine le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left m b) _) ?_
  simp only [buyPrice,mul_add]
  omega

theorem buy_time (g : A.shallow r) (v : Tentative A F U p C β₀)
    (d : volume univ β₀.h < k*(m*n)) :
    m*(buy A F U m k β₀).cost ≤
      k*(m*buyPrice r n) + unitPrice r*volume univ β₀.h := by
  induction k generalizing β₀ with
  | zero => simp at d
  | succ k ih =>
    have a := trial_ok (m:=m) v
    rw [Nat.succ_mul]
    simp only [buy]
    cases y : (trial A F U m β₀).value.pick with
    | none =>
      simp only
      have := free_time (m:=m) g v
      omega
    | some u =>
      simp only
      have h := ih (promoted v a y).1 (reduced v a y d)
      have l := more_time g v y
        (t:=(buy A F U m k (promote β₀ (trial A F U m β₀).value u).value).cost)
      omega

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
