import FastLDMI.Tier.Service.Solvers

/-! # Aggregating the solver and report bounds -/

open Finset
namespace FastLDMI.Tier.Service
open Numeric Numeric.Dispatch Numeric.Dynamic Scaling
noncomputable section

variable {m k H M N u s a b j d l h e c f g y W D R : ℕ}
    {policy : Traverse.Policy} {mode : Adapt.Mode} {tax : Tariff}
    {B C ε : ℝ}

variable (x : Currency B C ε N c) (z : Fits N m M H u s h mode)
include x z

theorem adaptation (w : k ≤ m) (R b : ℕ) :
    Reform.price C ε N m k H u s mode ≤ 1050 * units c N M h R b := by
  have p : m ≤ N := (Nat.le_succ _).trans (smaller z w).1
  have v : (Sweep.charge C ε m+64)*m^2*s ≤ units c N M h R b := by
    calc
      _ ≤ c*N^2*h := Nat.mul_le_mul (Nat.mul_le_mul
        ((Nat.add_le_add_left (by decide : 64 ≤ 2048) _).trans (x.sweep m p))
        (Nat.pow_le_pow_left p _)) z.clock
      _ ≤ _ := by unfold units; ring_nf; omega
  have t := (square_fee x z w R b).1
  have a := adaptive x z w R b
  unfold Reform.price
  omega

theorem installed (w : k ≤ m) (g : d ≤ R) (b : ℕ) :
    Install.costBound B C ε N m m k H M u s d mode ≤ 10000 * units c N M h R b := by
  have f := inversion x z w g b
  have y := odd x z w g b
  have t := adaptation x z w R b
  have p := (square_fee x z w R b).1
  have a := one x z R b
  have i : (m+m+(k+k)+1)^2 ≤ units c N M h R b := by
    apply (Nat.pow_le_pow_left _ 2).trans (square x z R b)
    have := z.wide
    omega
  unfold Install.costBound Replay.price Reform.cost
  omega

/-- The same inequality accounts for positive and empty selections, a
traversal of any length allowed by the regime, and opening no packet. -/
theorem total (w : k ≤ m) (t : Payment tax c N M)
    (g : j+a ≤ R) (d₀ : j+d ≤ R) (b : ℕ) :
    amount B C ε tax N m k H M u s a b j d mode ≤ 100000 * units c N M h R b := by
  have o := opening x z w (Nat.le_of_add_left_le g) b
  have y := request z t g b
  have i := installed x z w d₀ b
  have a := one x z R b
  unfold amount
  omega


end
end FastLDMI.Tier.Service
