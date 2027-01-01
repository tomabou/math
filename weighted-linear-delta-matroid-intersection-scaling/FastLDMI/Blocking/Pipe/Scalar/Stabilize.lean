import FastLDMI.Blocking.Pipe.Scalar.CycleFund

/-! The search dispatches while the unresolved count remains positive. A linear fuel cap follows from the initial cursor volume and the logarithmic halving potential. -/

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

def stabilize (y : Inquiry n N V W K) (A : Readout n I K) :
    ℕ → Pulse n → Result (Pulse n)
  | 0,x => ⟨x,test1+produce 1⟩
  | k+1,x =>
    let z := activeCount x.ask
    let w := test1+fetch1+callWith 1+z.cost+test1
    if z.value = 0 then ⟨x,w+produce 1⟩
    else
      let u := y.cycle A x z.value
      let t := stabilize y A k u.value
      ⟨t.value,w+callWith 4+u.cost+arith1+callWith 4+t.cost+produce 1⟩

def solve (y : Inquiry n N V W K) (A : Readout n I K) (x : Pulse n) :=
  let t := y.stabilize A (3*n+2) x
  Result.mk t.value (2*arith1+callWith 4+t.cost+produce 1)

theorem rank_bound (d : Below x₀.pos) : weight x₀ ≤ 2*(n*n) := by
  have e : volume univ x₀.pos ≤ ∑ _i : Fin n, n :=
    sum_le_sum (fun i _ => le_trans (d i) i.isLt.le)
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at e
  have z : (remaining x₀).card ≤ n := by simpa using card_le_univ (remaining x₀)
  have h := Nat.mul_le_mul_left n z
  unfold weight;omega

theorem fuel (d : Below x₀.pos) (g : 0 < G) (h : 0 < n) :
    meter G x₀ < (3*n+2)*(G*n) := by
  have m : x₀.ask.card ≤ n := by simpa using card_le_univ x₀.ask
  have w := rank_bound d
  have z := Nat.mul_le_mul_right n (Nat.le_mul_of_pos_left n g)
  have q := Nat.mul_le_mul_left (G*n) (Nat.log_le_self 2 (x₀.ask.card+1))
  have t := Nat.mul_le_mul_left (G*n) (Nat.add_le_add_right m 1)
  have v := Nat.mul_pos g h
  unfold meter
  ring_nf at z q t v w ⊢
  omega

end Inquiry

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
