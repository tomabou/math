import FastLDMI.Blocking.Pipe.Scalar.StabilizeTime

/-! Eliminate the invocation-local log potential. The remaining cursor weight can be carried unchanged into the next price period. -/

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

theorem smooth {fee first G d₀ x y steps : ℕ}
    (a : first*G*n + 8100000*steps*(d₀+2*y) ≤
      110*(n+1)*G*n + 8100000*steps*((x+G*n*j)+2*x))
    (q : fee ≤ first+20) (l : n+1 ≤ 8*steps) (h : y ≤ d₀) (b : j ≤ k) :
    fee*G*n + 24300000*steps*y ≤
    24300000*steps*x + 8100000*steps*((k+1)*G*n) := by
  have y₁ := Nat.mul_le_mul_left (8100000*steps) h
  have b₁ := Nat.mul_le_mul_left (8100000*steps*G*n) b
  have c : fee ≤ first+20*(n+1) := by omega
  have u := Nat.mul_le_mul_right (G*n) c
  have r := Nat.mul_le_mul_right (G*n*130) l
  ring_nf at a y₁ b₁ u r ⊢
  omega

theorem solve_time (g : Available ω₀ t δ) (v : ScaleOK ω₀ t r)
    (a : Answers ω₀ χ) (e : Faithful A R χ x₀) (h : A.shallow r) :
    (ω₀.solve A x₀).cost*ω₀.table.group*n +
      24300000*(t*ω₀.steps)*weight (ω₀.solve A x₀).value ≤
    24300000*(t*ω₀.steps)*weight x₀ +
      8100000*(t*ω₀.steps)*((Nat.log 2 (n+1)+1)*ω₀.table.group*n) := by
  have b := stabilize_time (k:=3*n+2) g v a e h
  simp only [solve]
  apply smooth (j:=Nat.log 2 (x₀.ask.card+1)) (d₀:=meter ω₀.table.group
    (ω₀.stabilize A (3*n+2) x₀).value) b (by scalar_charges) v.width
  · exact Nat.le_add_right ..
  exact Nat.log_mono_right (Nat.add_le_add_right (by simpa using card_le_univ x₀.ask) _)

end Inquiry

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
