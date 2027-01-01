import FastLDMI.Blocking.Pipe.Scalar.Stake

/-! A complete speculative round selects a bounded batch. The pressure inequality applies simultaneously to every compatible replay obstruction. -/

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

structure Batch (A : Readout n I K) (F U : Finset (Fin n)) (p : CursorMap n)
    (B : ℕ) (D : Finset (Fin n)) : Prop where
  small : D ⊆ U
  size : D.card ≤ 8*B
  covers : exhausted A F p D
  pressure : ∀ S q, Obstruction A F U p D S q →
    stake B n*S.card + U.card*volume S q ≤ U.card*volume S p +
      U.card*n*(S ∩ D).card + reserve U.card (stake B n) S D q

def forecast (A : Readout n I K) (F U : Finset (Fin n)) (p : CursorMap n)
    (B m : ℕ) : Result (Finset (Fin n)) :=
  let x := openBank U p B
  let t := buy A F U m (8*B+1) x.value
  ⟨t.value,callWith 3+x.cost+2*arith1+callWith 6+t.cost+produce 1⟩

theorem bank_fuel (d : U.Nonempty) :
    volume univ (bank U p G).h < (8*G+1)*(U.card*n) := by
  have l : U.card ≤ n := by simpa using card_le_univ U
  have k := card_pos.mpr d
  have y := Nat.mul_pos k (lt_of_lt_of_le k l)
  rw [bank_total,stake,Nat.succ_mul (8*G),mul_right_comm,←mul_assoc]
  omega

theorem forecast_ok (a : Below p) (d : U.Nonempty) :
    Batch A F U p G (forecast A F U p G U.card).value := by
  simp only [forecast,openBank_eq]
  have t := buy_ok (A:=A) (F:=F) (bank_valid a) (bank_fuel (p:=p) (G:=G) d)
  refine ⟨t.decr,?_,t.covers,?_⟩
  · have h := t.size
    rw [show (bank U p G).D = ∅ from rfl,card_empty,Nat.zero_add] at h
    omega
  intro S q y
  have z := t.cut S q y
  rw [bank_volume y.small] at z
  simpa only [bank,inter_empty,card_empty,mul_zero,add_zero] using z

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
