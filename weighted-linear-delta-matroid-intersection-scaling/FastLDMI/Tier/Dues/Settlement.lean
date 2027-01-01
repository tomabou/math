import FastLDMI.Tier.Dues.Bill

/-! # Finance one sparse request with packet withdrawals -/

open Finset
namespace FastLDMI.Tier.Dues
open Service
noncomputable section
variable {m k H a b p q : ℕ} {ε : ℝ} {t : Traverse.Policy}


section
variable {M N u s h γ j d l c f y r i p' q' : ℕ} {B C : ℝ} {tax : Tariff}

def finish (B C ε : ℝ) (N m k j d M u s : ℕ) :=
  bill B C ε N m k (j+d) M u s + 1 + 4200*(m+1)^2

def price (B C ε : ℝ) (tax : Tariff) (N m k M u s a b j d : ℕ) :=
  opening C ε m k s M a b + tax j a b + 64 + finish B C ε N m k j d M u s

variable (x : Currency B C ε N γ) (z : Service.Fits N m M H u s h .short)
include x z


theorem total (e : M^2 ≤ 4*N) (w : k ≤ m) (t : Payment tax γ N M)
    (g : j+a ≤ r) (d₀ : j+d ≤ r) (b : ℕ) :
    price B C ε tax N m k M u s a b j d ≤ 100000 * units γ N M h r b := by
  have q := open_le x z w (Nat.le_of_add_left_le g) b
  have f := request z t g b
  have l := bill_le x z e w d₀ b
  have a := one x z r b
  have b := (square_fee x z w r b).1
  unfold price finish
  omega

theorem paid (e : M^2 ≤ 4*N) (v : Charge t m a b p q k j d f)
    (j₀ : Payment tax γ N M) (r : t.threshold = M)
    (l : p' ≤ p+2*t.threshold) (w : q' ≤ q+m^2)
    (o : y ≤ price B C ε tax N m k M u s (a-p) (b-q) j d) :
    y + stowed γ N M p' q' ≤ stowed γ N M a b + Service.fee γ N M * (M*h+f) := by
  refine settle z v.col v.area (by omega) w (o.trans (total x z e v.steps j₀ ?_ ?_ _))
  · have := v.pick; have := z.pos; omega
  have := v.pick; have := v.edges; have := z.pos; omega

end
end
end FastLDMI.Tier.Dues
