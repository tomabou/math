import NR15.Flag.ClockPins
/-! The common portion of the two paths starts at position zero.
It has the same dimensions and number of stages in both frames. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands Finset NR15.Run
open NR53.Front (Cabinet)
open NR15.Tier.Fold
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b N R H h : ℕ}
  {x : Cabinet F} {i j : Fin n}
  {q r s : Slot x} {p : Level.Sound n x}

variable {y : Cabinet F} {p' : Level.Sound m y} {z : Slot y}
    {σ : Fin n → Fin m} {u : Log} {Z : Set (Fin n)}
    {e g : ℕ}
    (p₀ : Level.Sound n x) (p₁ : Level.Sound m y)
    (g₀ : Ordered.Growing n x 0)
    (a : Retained x y u σ Z)

variable {z' : Slot y} (v : Lift p₀ p₁ u σ q z)

namespace Lift
include v g₀ a


variable {l₀ : Slot x → ℕ} {l₁ : Slot y → ℕ}
   (stamp : ∀ c c', Lift p₀ p₁ u σ c c' → l₁ c' = l₀ c)
include stamp
theorem terminal_pin :
    finalPin N p₁ l₁ z = finalPin N p₀ l₀ q := by
  rw [finalPin, finalPin,address,address,v.level p₀ p₁ g₀ a,stamp _ _ v,v.same_width p₀ p₁]

theorem before_pin :
    previous N p₁ l₁ z = previous N p₀ l₀ q := by
  rw [previous,previous,← v.time p₀ p₁ g₀ a,
    terminal_pin p₀ p₁ g₀ a (v.slice p₀ p₁ g₀ a (Nat.sub_le _ _)) stamp]

theorem base_pin :
    address N p₁ l₁ z = address N p₀ l₀ q := by
  rw [address,address,stamp _ _ v,v.level p₀ p₁ g₀ a]
end Lift
end NR15.Flag.Aux.Ridge
