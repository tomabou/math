import FastLDMI.Global.Finder.Stripe

/-! # Charge of scalar planning and screening -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
noncomputable section

namespace Inventory
variable 
    {M R L a n x y f h c : ℕ}

variable {m b k t e r : ℕ}

namespace Box
variable {β g : ℕ} (u : Box M L n m)
include u

theorem base_bill (r : 1 ≤ R) (p : 0 < β) :
    M^2 * (1+b) + R*n ≤ β * allowance M L a n m R b e := by
  apply le_trans _ (Nat.le_mul_of_pos_left _ p)
  unfold allowance
  apply le_trans _ (Nat.le_add_right ..)
  rw [mul_add R]
  exact Nat.add_le_add (Nat.le_mul_of_pos_left _ r)
    (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ u.rows))

theorem total (z : stripe M L n m ^ 2 * t ≤ 2*n) (size : n ≤ a)
    (s : b ≤ R*(M*L)) (r : 1 ≤ R) (charge : k ≤ b+t*(R+e))
    (p : 0 < β) (v : g ≤ M^2) (j : g.log2+1 ≤ R) :
    (50+M*(10*M+55))+1+(16+1+
      (60+g*27+110*(g.log2+1)*n+50*n+1+
        (3+t*11+b*(t*29+n*22)+1800*β*m*stripe M L n m*(k+t*stripe M L n m)))) ≤
      20000*β*allowance M L a n m R b e := by
  have h := u.base_bill (b := b) (a := a) (e := e) r p
  have f := u.bill z size s r charge
  have d : 1 ≤ stripe M L n m := le_max_left ..
  have m₁ := Nat.one_le_pow 2 _ d
  have t₁ := (Nat.le_mul_of_pos_left t m₁).trans z
  have a₁ := Nat.mul_le_mul_right n j
  have g₁ := u.low
  have t₂ : t*29+n*22 ≤ 80*M^2 := by omega
  have h₁ : M ≤ M^2 := by simpa [sq] using Nat.le_mul_of_pos_left M u.base
  linarith only [h,h₁,u.base,v,t₁,a₁,g₁,Nat.mul_le_mul_left b t₂,
    Nat.mul_le_mul_left (1800*β) f,
    Nat.zero_le (R*n),Nat.zero_le (M^2*b),Nat.zero_le (M^2)]
end Box

end Inventory

end
end FastLDMI.Global.Finder
