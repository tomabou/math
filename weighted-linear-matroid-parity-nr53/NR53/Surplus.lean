import NR53.Inflate
import NR53.Capacity

/-! Counting the axes in excess of degree.
The doubled test charges two only to the real pairs in the basis. -/
set_option autoImplicit false
namespace NR53.Cleared
open Finset Locations
variable {F : Type} [Field F] {r p e v : ℕ} {A : Mat F r p} {D : Prices r e}
  {B Z : Selection p} {w : Fin p → ℤ} {P : Selection r} {G : Locations r e v}

theorem charge (w : Fin p → ℤ) (B Z : Selection p) :
    cost (fun i => 2*w i + if i ∈ Z then 0 else 2) B =
      2*cost w B + 2*((B \ Z).card:ℤ) := by
  have h : B \ Z = B.filter (fun i => i ∉ Z) := by ext; simp
  rw [cost,sum_add_distrib,← mul_sum,cost,h,card_filter,Nat.cast_sum,mul_sum]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ Z <;> simp [hi]

theorem surplus (h : Cleared A w D B P Z) (g : G.Fits D) :
    (∑ k, (G.nodes univ).excess k) ≤ 2*(B \ Z).card := by
  let x := G.nodes univ
  let f := fun k => if x.deg k ≤ x.load k then 1 else 0
  have small (k) : f k ≤ 1 := by unfold f; split <;> omega
  have t := (g.both h small).bound h.basis
  rw [charge,← h.exactCost,← Prices.twice_lower] at t
  have a := rise (g.binary small) univ
  rw [← sum_sub_distrib] at a
  have b (k) : (x.load k:ℤ)*f k - (x.deg k:ℤ)*f k = x.excess k := by
    unfold Sites.excess f
    split <;> simp <;> omega
  change _ = ∑ k, ((x.load k:ℤ)*f k - (x.deg k:ℤ)*f k) at a
  simp only [b,← Nat.cast_sum] at a
  unfold Weak.lower at t
  change (∑ k, x.excess k) ≤ _
  omega

end NR53.Cleared
