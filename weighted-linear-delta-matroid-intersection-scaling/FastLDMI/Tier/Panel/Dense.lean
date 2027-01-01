import FastLDMI.Tier.Panel.Physical

/-! # Full opening on a clean input at fourth-root cost -/

open Finset
namespace FastLDMI.Tier.Panel
open Numeric Numeric.Dispatch Numeric.Dynamic Scaling Service
noncomputable section

variable {m k H M N u s a b j d l h e c f g y W D R : ℕ}
    {policy : Traverse.Policy} {mode : Adapt.Mode} {tax : Tariff}
    {B C ε : ℝ}

variable (x : Currency B C ε N c) (z : Fits N m M H u s h mode)
include x z

def Fixed (tax : Tariff) (c N u : ℕ) := ∀ j, tax j 0 0 ≤ c*N^2*u

omit z in
theorem bound (y : Fits N m M H u s u .dense)
    (w : k ≤ m) (t : Fixed tax c N u) (j : ℕ) (v : j ≤ m) :
    amount B C ε tax N m k H M u s 0 0 j 0 .dense ≤ fee c N M * (M*u) := by
  have b : j ≤ N := v.trans ((Nat.le_succ _).trans (smaller y w).1)
  let d := units c N M u 0 0
  have o := opening x y w (le_refl 0) 0
  have v₀ : Trial.pivotCost B C ε N m k (j+0) M u .dense ≤ 225*d :=
    inversion x y w (d:=0) (le_refl 0) 0
  have v₁ : Trial.cost B C ε N m k (j+0) u M .dense ≤ 450*d := by
    have q : Trial.requests B C ε N k (j+0) u M .dense ≤ 2*d := by
      have u₀ := (smaller y w).2.1
      have i : k+1+(j+0) ≤ 2*N := by omega
      calc
        _ ≤ c*N*(2*N*u) := Nat.mul_le_mul (Nat.mul_le_mul_right _ x.odd)
          (Nat.mul_le_mul_right _ i)
        _ = _ := by unfold d units; ring
    have p := (square_fee x y w 0 0).1
    unfold Trial.cost
    unfold d at *
    omega
  have i : (m+m+(k+k)+1)^2 ≤ d := by
    apply (Nat.pow_le_pow_left _ 2).trans (square x y 0 0)
    have := y.wide; omega
  have s₀ : tax j 0 0 ≤ d := by simpa [d,units,Nat.mul_assoc] using t j
  have t₀ := adaptation x y w 0 0
  have p := (square_fee x y w 0 0).1
  have q := one x y 0 0
  calc
    _ ≤ 100000*d := by
      unfold amount Install.costBound Replay.price Reform.cost
      unfold d at *
      omega
    _ ≤ _ := by
      have l : N^2 ≤ N*M^2 := by rw [pow_two N]; exact Nat.mul_le_mul_left _ y.cover
      calc
        _ = 100000*c*N^2*u := by unfold d units; ring
        _ ≤ 100000*c*(N*M^2)*u := by gcongr
        _ ≤ _ := by unfold fee; ring_nf; omega


end
end FastLDMI.Tier.Panel
