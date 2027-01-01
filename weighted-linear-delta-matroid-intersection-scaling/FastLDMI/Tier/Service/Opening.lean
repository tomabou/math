import FastLDMI.Tier.Service.Currency

/-! # Paying for traversal and construction of the expanded grid -/

open Finset
namespace FastLDMI.Tier.Service
open Numeric Numeric.Dispatch Numeric.Dynamic Scaling
noncomputable section

variable {m k H M N u s a b j d l h e c f g y W D R : ℕ}
    {policy : Traverse.Policy} {mode : Adapt.Mode} {tax : Tariff}
    {B C ε : ℝ}

variable (x : Currency B C ε N c) (z : Fits N m M H u s h mode)
include x z

theorem issuance (w : a ≤ R) (b : ℕ) :
    Stream.issuePrice m a b ≤ 49152 * units c N M h R b := by
  have p : m+1 ≤ N := (smaller z (k:=m) le_rfl).1
  have q := Nat.pow_le_pow_left p 2
  have j := Nat.mul_le_mul p w
  have y := square x z R b
  have u := columns x z R b
  have t := area x z R b
  simp only [pow_two] at q y
  rw [Stream.issuePrice,Nat.mul_add (m+1)]
  omega

theorem square_fee (w : k ≤ m) (R b : ℕ) :
    (m+1)^2 ≤ units c N M h R b ∧ k ≤ units c N M h R b := by
  have p := Nat.pow_le_pow_left (smaller z w).1 2
  have z := p.trans (square x z R b)
  exact ⟨z,(w.trans (Nat.le_succ _)).trans
    ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans z)⟩

theorem material (w : k ≤ m) (g : a ≤ R) (b : ℕ) :
    Stream.materialPrice C ε m k s M a b ≤ 4900 * units c N M h R b := by
  let n := Material.scale (Stream.GridSize m k)
  have q : n ≤ N := (smaller z w).2.2.2
  have p : Material.price C ε n ≤ c*N := Nat.mul_le_mul (x.sweep n q) q
  have l : 9*Material.price C ε n*(n*s+M*(4*a)) ≤ 36 * units c N M h R b := by
    calc
      _ ≤ 9*(c*N)*(N*h+M*(4*R)) := by gcongr; exact z.clock
      _ ≤ _ := by unfold units; ring_nf; omega
  have o := one x z R b
  have v := area x z R b
  obtain ⟨i,j⟩ := square_fee x z w R b
  have i := (Nat.pow_le_pow_left (Nat.le_succ m) 2).trans i
  change 9*Material.price C ε n*(n*s+M*(4*a)) + 600*(b+m^2+6*k)+16 ≤ _
  omega

theorem opening (w : k ≤ m) (g : a ≤ R) (b : ℕ) :
    Stream.openingPrice C ε m k s M a b ≤ 60000 * units c N M h R b := by
  obtain ⟨i,_⟩ := square_fee x z w R b
  have p := issuance x z g b
  have u := material x z w g b
  unfold Stream.openingPrice Stream.reportPrice
  omega

omit x in
theorem request (t : Payment tax c N M) (g : j+a ≤ R) (b : ℕ) :
    tax j a b ≤ units c N M h R b := by
  apply (t j a b).trans
  exact Nat.mul_le_mul_left c (Nat.add_le_add_right
    (Nat.add_le_add (Nat.le_mul_of_pos_right _ z.time) (Nat.mul_le_mul_left _ g)) _)


end
end FastLDMI.Tier.Service
