import FastLDMI.Global.Finder.Box

/-! # Separating the linear work and overlap charge -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
noncomputable section

namespace Inventory
variable 
    {M R L a n x y f h c : ℕ}

variable {m b k t e r : ℕ}

def allowance (M L a n m R b e : ℕ) :=
  R*(M^2*(1+b)+m*n) + rate M a L * e

namespace Box
variable (u : Box M L n m)
include u

theorem source (s : b ≤ R*(M*L)) :
    m*stripe M L n m*b ≤ M^2*b + R*(m*n) := by
  unfold stripe
  rcases max_choice 1 (min n m/(M*L)) with h|h
  · rw [h,mul_one]
    exact (Nat.mul_le_mul_right b u.high).trans (Nat.le_add_right ..)
  rw [h]
  have x := Nat.div_mul_le_self (min n m) (M*L)
  have y := Nat.mul_le_mul_left (m*(min n m/(M*L))) s
  apply le_trans _ (Nat.le_add_left ..)
  linarith only [y,Nat.mul_le_mul_left (m*R) (x.trans (min_le_left ..))]

theorem bill (z : stripe M L n m ^ 2 * t ≤ 2*n) (size : n ≤ a)
    (s : b ≤ R*(M*L)) (pos : 1 ≤ R) (charge : k ≤ b+t*(R+e)) :
    m*stripe M L n m*(k+t*stripe M L n m) ≤ 10*allowance M L a n m R b e := by
  let d := stripe M L n m
  have w : 1 ≤ d := le_max_left ..
  have y : m*d*(t*d) ≤ 2*m*n := u.front z
  have c : m*d*t ≤ 2*m*n := by
    apply (Nat.le_mul_of_pos_right _ w).trans
    linarith only [y]
  have q : m*d*b ≤ M^2*b + R*(m*n) := u.source s
  have a₀ : m*d*t ≤ 4*rate M a L := u.across z size
  change m*d*(k+t*d) ≤ _
  unfold allowance
  linarith only [Nat.mul_le_mul_left (m*d) charge,Nat.mul_le_mul_right e a₀,q,y,
    Nat.mul_le_mul_right R c,Nat.le_mul_of_pos_left (M^2*b) pos,
    Nat.le_mul_of_pos_left (m*n) pos,Nat.zero_le (R*M^2),
    Nat.zero_le (R*(M^2*b)),Nat.zero_le (R*(m*n)),Nat.zero_le (rate M a L*e)]
end Box

end Inventory

end
end FastLDMI.Global.Finder
