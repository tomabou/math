import FastLDMI.Blocking.Pipe.Scalar.PledgeProof

/-! Scale the clock by the current unresolved count. The cursor potential is then fully covered by the charge in the account equation. -/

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

def trialPrice (r n : ℕ) := spanCost r n + 64*(n+1)
def buyPrice (r n : ℕ) := trialPrice r n + 220*(n+1)

theorem absorbed (g : A.shallow r) (v : Tentative A F U p C β₀)
    (e : volume univ (trial A F U m β₀).value.spent + j ≤ volume univ β₀.h) :
    m*(trial A F U m β₀).cost + unitPrice r*j ≤
      m*trialPrice r n + unitPrice r*volume univ β₀.h := by
  have a := trial_ok (m:=m) v
  have t := Nat.mul_le_mul_left m (trial_time (m:=m) (F:=F) (U:=U) (β₀:=β₀) g)
  change m*(_+_) ≤ m*(trialPrice r n + _) at t
  rw [mul_add,mul_add,mul_left_comm m (unitPrice r),mul_left_comm m (unitPrice r)] at t
  have l : m*volume univ β₀.b + j ≤
      m*volume univ (trial A F U m β₀).value.pos + volume univ β₀.h := by
    have := a.debit univ
    omega
  have h := Nat.mul_le_mul_left (unitPrice r) l
  rw [mul_add,mul_add] at h
  omega

theorem free_time (g : A.shallow r) (v : Tentative A F U p C β₀) :
    m*(test1+arith1+callWith 5+(trial A F U m β₀).cost+fetch1+test1+fetch1+produce 1) ≤
      m*buyPrice r n + unitPrice r*volume univ β₀.h := by
  have a := trial_ok (m:=m) v
  have d : volume univ (trial A F U m β₀).value.spent + 0 ≤ volume univ β₀.h := by
    have := a.balanced.total
    omega
  have w := absorbed g v d
  rw [mul_zero,add_zero] at w
  simp only [buyPrice,mul_add] at *
  scalar_charges

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
