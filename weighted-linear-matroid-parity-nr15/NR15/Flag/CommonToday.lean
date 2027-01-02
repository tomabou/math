import NR15.Flag.CommonFloor
import NR15.Ages.Balances
set_option autoImplicit false
noncomputable section
namespace NR15.Terrain
open NR53 NR15.Digit NR15.Stairs NR15.Tune NR15.Tenure
open NR15.Flag.Tail
open NR15.Tier.Study (radius)
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F}
  {n w d v : ℕ} {a : Design}

theorem Floor.common_today (p : Floor a t w n d) (le : v ≤ w) (h : w ≤ 2*v)
    (b : Port.Book F) :
    Common.Conditions (pitch a t w d) n t b (cap (radius t) v) := by
  have z := NR15.Ages.side_twice (R₀:=radius t) (by have := p.pos;omega) le h
  have q := Nat.mul_le_mul z z
  rw [show ∀ a : ℕ, 2*a*(2*a) = 4*(a*a) by intro;ring] at q
  refine p.common_window ?_ ?_ b
  · unfold cap side
    positivity
  change 8*cap (radius t) v ≤ 1024*cap (radius t) w
  unfold cap
  omega

end NR15.Terrain

