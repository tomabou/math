import NR53.ReserveTakeCost
import NR53.WhileCost

/-! The code for draining the queue takes the policy, the queue and a public upper bound. Its cost depends on the actual trace. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ}
open Front
variable {f₁ : ℕ → ℕ}
variable {x : I → X} {p₁ : X → Pane F} {q₁ : X → Index} {y₁ : X → Stick F}
  {k₁ i₁ j₁ : X → ℕ} {a₁ : X → Reply}
variable {o₁ : X → Log F} {x₁ : X → Data F} {d₁ : X → Ids}
  {r₁ : X → Dir} {v₁ : X → Union.Links} {w₁ : X → Header}
variable {B : I → Data F} {R : I → Dir} {K J N P : I → ℕ} {D : I → Ids}
  {Y : I → Stick F} {O : I → Log F} {Q : I → Index}
variable {Z : I → Office F} {z₁ : X → Office F} {A : I → Reply}
variable {D' D'' : I → Ids} {S₁ S₂ : I → Station F} {Y₀ : I → Climber F}
variable {E₀ : I → Agenda} {U : I → Bins} {u₁ : X → Bins} {e₁ : X → Agenda}
  {b₁ : X → Mem Bool} {C : I → Config F} {L : I → ℕ}
variable {W W' : I → Queue F} {P : I → Policy F} {w₂ : X → Queue F}
  {p₂ : X → Policy F} {h₁ : X → Header}

section

namespace DTask

end DTask

end

/-! Public bounds for the guard. The quadratic quantity is computed by scalar operations and does not charge the loop for unused iterations. -/
def ceilingWork (n k d : ℕ) :=
  overhead k * (n*(n+1)+(2*d+2*(n*(n+1))+6*n)*(k+1))

def fuel (p : Policy F) (d : ℕ) (w : Queue F) :=
  (w.2.1.1 + 2*p.1.2.2.1)*(p.1.2.2.2+1) + ceilingWork p.1.2.2.1 p.1.2.2.2 d

theorem fixed_ceiling (n : Fixed F i₁) (k : Fixed F k₁) (d : Fixed F j₁) :
    Fixed F (fun i => ceilingWork (i₁ i) (k₁ i) (j₁ i)) := by
  have a := n.times (n.inc (.num 1))
  have b := k.inc (.num 1)
  exact (((Fixed.num 4).times b).inc (.num 1)).times (a.inc
    ((((Fixed.num 2).times d).inc ((Fixed.num 2).times a)).inc ((Fixed.num 6).times n) |>.times b))

theorem fixed_fuel (p : Fixed F p₂) (d : Fixed F i₁) (w : Fixed F w₂) :
    Fixed F (fun i => fuel (p₂ i) (i₁ i) (w₂ i)) := by
  have n := p.fst.snd.snd.fst
  have k := p.fst.snd.snd.snd
  exact ((w.snd.fst.fst.inc ((Fixed.num 2).times n)).times
    (k.inc (.num 1))).inc (fixed_ceiling n k d)

end NR53.Reserve
