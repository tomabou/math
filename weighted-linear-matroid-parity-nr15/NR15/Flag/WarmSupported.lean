import NR15.Flag.WarmRows
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands Finset NR15.Run
open NR53.Front (Cabinet)
open NR15.Tier.Fold
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d k l m b N R H h : ℕ}
  {x : Cabinet F} {i j : Fin n}
  {q r : Slot x} {p : Level.Sound n x}

variable {y : Cabinet F} {p' : Level.Sound m y} {z : Slot y}
    {σ : Fin n → Fin m} {u : Log} {Z : Set (Fin n)}
    {e g : ℕ}
    (p₀ : Level.Sound n x) (p₁ : Level.Sound m y)
    (g₀ : Ordered.Growing n x 0)
    (a : Retained x y u σ Z)

variable (v : Lift p₀ p₁ u σ q z)

open NR53.Front NR53.Phys.Drain NR53.Branched.Rescan.Period NR53.Skew
open Ordered NR53.Wedge NR53.Skew.Hubs
variable {E : Pullback F n} {E' : Pullback F m}
    {L L' K K' : Type} [DecidableEq L] [DecidableEq L']
    {τ : Reprice.Task K n} {τ' : Reprice.Task K' m}
    {A : Matrix (Fin n) (Fin n) F} {A' : Matrix (Fin m) (Fin m) F}
    {f : L → K} {pay : L → ℤ} {f' : L' → K'} {pay' : L' → ℤ}
    {s : Fin n → ℤ} {s' : Fin m → ℤ}
    {V : Publication F n L} {V' : Publication F m L'}
    {alt : Alt A} {alt' : Alt A'}
    (g₁ : Ordered.Growing m y 0)
    (b₀ : Bound.Broad n x) (b₁ : Bound.Broad m y)
    (w₀ : Tide x A τ f pay s V alt E 0)
    (w₁ : Tide y A' τ' f' pay' s' V' alt' E' 0)
    {P : (Fin n → F) →ₗ[F] (Fin m → F)}
    (map : ∀ i, Aux.survives x u i → P (axis F i) = axis F (σ i))

namespace Lift
include p₀ p₁ g₀ a v g₁ b₀ b₁ w₀ w₁ map


/-- A transported row has no nonzero coordinate outside the retained
leg set. Two linear extensions of the map on the retained axes must
agree on this row. -/
theorem row_saved (t : top q ≤ d)
    {X : Fin n → F} (f₀ : ∀ j, X j ≠ 0 → j ∈ Body p₀ q)
    (h : E d X i ≠ 0) : Aux.survives x u i := by
  by_contra! del
  let Φ : (Fin n → F) →ₗ[F] (Fin m → F) :=
    (LinearMap.proj i).smulRight (axis F (σ i))
  have altered : ∀ j, Aux.survives x u j → (P+Φ) (axis F j) = axis F (σ j) := by
    intro j b
    have ne : i ≠ j := by rintro rfl; exact del b
    rw [LinearMap.add_apply,map _ b]
    suffices Φ (axis F j) = 0 by rw [this,add_zero]
    change axis F j i • axis F (σ i) = 0
    rw [axis,Pi.single_eq_of_ne ne,zero_smul]
  have eq : top q + (top z + (d-top q)) = top z+d := by omega
  have y := v.rows_at p₀ p₁ g₀ a g₁ b₀ b₁ w₀ w₁ map t eq f₀
  have x := v.rows_at p₀ p₁ g₀ a g₁ b₀ b₁ w₀ w₁ altered t eq f₀
  rw [LinearMap.add_apply,← y,add_eq_left] at x
  have r : E d X i • axis F (σ i) = 0 := x
  have z := congrFun r (σ i)
  exact h (by simpa [axis] using z)

end Lift
end NR15.Flag.Aux.Ridge
