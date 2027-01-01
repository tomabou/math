import FastLDMI.Tier.Dues.Expand

/-! # Pay the sparse matrix kernel and opening from the ordinary service units -/

open Finset
namespace FastLDMI.Tier.Dues
open Service
noncomputable section
variable {m k H a b p q : ℕ} {ε : ℝ} {t : Traverse.Policy}


section
variable {M N u s h γ j d l c f y r i p' q' : ℕ} {B C : ℝ} {tax : Tariff}
variable (x : Currency B C ε N γ) (z : Service.Fits N m M H u s h .short)
include x z

theorem local_work (e : M^2 ≤ 4*N) (d₀ : d ≤ r) (b : ℕ) :
    17500*work m M d ≤ 50*units γ N M h r b := by
  have q := (Service.smaller z (k:=m) le_rfl).1
  have v : 2048 ≤ γ := (Nat.le_add_left _ _).trans (x.sweep 0 (Nat.zero_le _))
  have y : work m M d ≤ 5*N^2 + N*M*r := by
    calc
      _ ≤ N*(N+4*N+M*r) := Nat.mul_le_mul q
        (Nat.add_le_add (Nat.add_le_add q e) (Nat.mul_le_mul_left _ d₀))
      _ = _ := by ring
  have a := Nat.le_mul_of_pos_right (N^2) z.time
  calc
    _ ≤ 50*(2048*(N^2*h+N*M*r+b)) := by omega
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ v)

theorem large (r b : ℕ) : Sweep.charge C ε m*m^2*s ≤ units γ N M h r b := by
  have p := (Nat.le_succ m).trans (Service.smaller z (k:=m) le_rfl).1
  calc
    _ ≤ γ*N^2*h := Nat.mul_le_mul (Nat.mul_le_mul
      ((Nat.le_add_right _ _).trans (x.sweep m p)) (Nat.pow_le_pow_left p _)) z.clock
    _ ≤ _ := by unfold units; ring_nf; omega

theorem bill_le (e : M^2 ≤ 4*N) (w : k ≤ m) (v : d ≤ r) (b : ℕ) :
    bill B C ε N m k d M u s ≤ 726*units γ N M h r b := by
  have a := inversion x z w v b
  have f := Service.odd x z w v b
  have q := large x z r b
  have b := local_work x z e v b
  unfold bill solverFee
  omega

theorem open_le (w : k ≤ m) (g : a ≤ r) (b : ℕ) :
    opening C ε m k s M a b ≤ 60400*units γ N M h r b := by
  have a := Service.opening x z w g b
  have u := (square_fee x z w r b).1
  unfold Stream.openingPrice at a
  unfold opening
  omega

end

end
end FastLDMI.Tier.Dues
