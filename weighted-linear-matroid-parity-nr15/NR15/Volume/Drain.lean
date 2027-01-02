import NR15.Volume.Ribbon

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Volume

open NR53 NR53.Wedge NR53.Wedge.Spin NR15.Ridge NR15.Crown NR15.Tower Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m d t w r e o u : ℕ}
  {i j x : Fin n} {a b c : Deck F n} {π ρ σ : Fin n → ℤ} {χ : Fin n → Bool}
  {f : ℕ → ℕ} {κ : Archive F (Fin n)} {L L₁ L₂ : List (Stroke F n)} {X : List (Fin n)}
  {α : Spin.Structure (Fin n)} {p : Mouth.Scale} {g : Fin n → ℕ}

variable {v : ℕ → ℕ} {y : Deck F n} {L₃ : List (Stroke F n)}


open NR15.Mouth NR15.Avenue
variable {P : Ridge.Layer n → Prop} {E : Finset ℕ} {r₀ : Stroke F n} {N R H D h : ℕ}


def opens (p : Scale) (a b : Deck F n) (L : List (Stroke F n)) :=
  fallen p L - weigh p (width a b L)

def spent (b c : Deck F n) (L₁ L₂ : List (Stroke F n)) (i : Fin n) :=
  min (future b L₁ i) (width b c L₂ i)

theorem balance (q : Trail a b L₁) (z : Trail b c L₂) (i : Fin n) :
    spent b c L₁ L₂ i + width a c (L₁++L₂) i =
      width a b L₁ i + width b c L₂ i := by
  unfold spent future width
  rw [q.low_append z]
  have := q.last i
  have := q.start i
  have := z.start i
  omega

theorem balance_sum (p : Scale) (q : Trail a b L₁) (z : Trail b c L₂) :
    weigh p (spent b c L₁ L₂) + weigh p (width a c (L₁++L₂)) =
      weigh p (width a b L₁) + weigh p (width b c L₂) := by
  rw [← plus,← plus]
  exact congrArg (weigh p) (funext (balance q z))

theorem split (p : Scale) (q : Trail a b L₁) (z : Trail b c L₂) :
    opens p a b L₁ + opens p b c L₂ + weigh p (spent b c L₁ L₂) =
      opens p a c (L₁++L₂) := by
  unfold opens
  rw [fallen_append]
  have := balance_sum p q z
  have := width_le p q
  have := width_le p z
  omega


end NR15.Volume
