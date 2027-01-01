import FastLDMI.Blocking.Pipe.Scalar.RemoteFund

/-! Slab cost includes reconstruction of all working masks. Remote and local cursor accounts keep their separate coefficients when carried forward. -/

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

variable {P : Finset (Fin n)}

def balance (t steps : ℕ) (p q : CursorMap n) :=
  24300000*(t*steps)*nearMass p + 376000*t*farMass steps p q*n

def term (t steps group n : ℕ) :=
  9000000*(t*steps)*((Nat.log 2 (n+1)+1)*group*n)

theorem recheck_extra (y : Inquiry n N V W K) (A : Readout n I K) :
    (y.recheck A P S p q).cost ≤ (y.send (distant P S p) q).cost +
    (y.solve A (start P S p (y.send (distant P S p) q).value)).cost + 100*(n+1) := by
  simp only [recheck,farJobs_eq,prepare_eq]
  scalar_charges

theorem recheck_price {t steps group x y oldU oldV newU newV j : ℕ}
    (e : k ≤ x+y+100*(n+1)) (l : n+1 ≤ 8*(t*steps))
    (a : x*group + 376000*t*newU ≤ 376000*t*oldU + 760000*(t*steps)*group)
    (b : y*group*n + 24300000*(t*steps)*newV ≤
      24300000*(t*steps)*oldV + 8100000*(t*steps)*((j+1)*group*n)) :
    k*group*n + (24300000*(t*steps)*newV + 376000*t*newU*n) ≤
    (24300000*(t*steps)*oldV + 376000*t*oldU*n) +
      9000000*(t*steps)*((j+1)*group*n) := by
  have f := Nat.mul_le_mul_right (group*n) e
  have z := Nat.mul_le_mul_right (100*group*n) l
  have c := Nat.mul_le_mul_right n a
  ring_nf at f z c b ⊢
  omega

theorem recheck_time (g : Available ω₀ t δ) (a : Answers ω₀ χ)
    (d : ω₀.Admissible P S p q χ) (w : Ground A R χ P S p)
    (v : ScaleOK ω₀ t r) (h : A.shallow r) (s : n ≤ ω₀.steps*ω₀.table.group) :
    (ω₀.recheck A P S p q).cost*ω₀.table.group*n +
      balance t ω₀.steps (ω₀.recheck A P S p q).value.pos (ω₀.recheck A P S p q).value.cross ≤
    balance t ω₀.steps p q + term t ω₀.steps ω₀.table.group n := by
  have e := w.valid (survey_truth g a d)
  have b := solve_time g v a e h
  have y := recheck_stable g a d w v.large
  rw [← recheck_value,near_end y.done,near_start] at b
  exact recheck_price (recheck_extra ω₀ A) v.width (remote_time g a s y) b

end Inquiry

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
