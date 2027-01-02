import NR15.Volume.Spend
import NR15.Volume.Hits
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


def credit (p : Scale) (h : ℕ) (κ : Archive F (Fin n)) (X : List (Fin n))
    (a c : Deck F n) (σ : Fin n → ℤ) (L : List (Stroke F n)) :=
  opens p a c L + h * reserve κ c σ X L

theorem credit_bound (p : Scale) (h : ℕ) (q : Height.Limited κ α X (k:ℤ))
    (a c : Deck F n) (σ : Fin n → ℤ) (L : List (Stroke F n)) :
    credit p h κ X a c σ L ≤ fallen p L + h*k := by
  have e := reserve_limit q c σ L
  exact Nat.add_le_add (Nat.sub_le ..) (Nat.mul_le_mul_left _ (by omega))

theorem monotone_credit (p : Scale) (h : ℕ) (q : Trail a b L₁) (v : Trail b c L₂) :
    credit p h κ X b c σ L₂ ≤ credit p h κ X a c σ (L₁++L₂) := by
  have y : reserve κ c σ X L₂ ≤ reserve κ c σ X (L₁++L₂) :=
    grow κ X (after q v)
  exact Nat.add_le_add (by have := split p q v; omega) (Nat.mul_le_mul_left h y)

theorem extras_pay (q : Trail a b L₁)
    (z : Scope p b χ (future b L₁) t)
    (j₀ : Fate κ b c L₂ χ ρ σ i (future b L₁) f)
    (v₀ : Firm c χ) (X : List (Fin n)) (h₀ : h ≤ p.2.2) :
    credit p h κ X b c σ L₂ + h * extras κ f b c L₂ i X (cut p b (future b L₁) i) ≤
      credit p h κ X a c σ (L₁++L₂) + h * hits p X L₁ := by
  have e := Nat.mul_le_mul_left h (j₀.pay q z.table v₀ (bounded p b (future b L₁) i) X)
  simp only [mul_add] at e
  have m₀ := Nat.mul_le_mul_left h (charge_hits q z X i)
  have m₁ := (Nat.add_le_add_left (Nat.mul_le_mul_right _ h₀) _).trans
    (charge_lost q j₀.course.trail z i)
  unfold credit
  omega


end NR15.Volume
