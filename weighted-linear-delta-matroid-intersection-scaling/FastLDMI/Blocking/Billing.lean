import FastLDMI.Blocking.Narrow
import FastLDMI.Blocking.Machine

/-!
Sum all narrow-product charges without presuming that every layer is
nonempty. If a group finishes, its squared pending rank times the
number of layers is bounded by the total size.
-/

namespace FastLDMI.Blocking.Root
open MM
noncomputable section

variable {K : Type} [Field K] {m n k W : ℕ} {s : Shape n}
  {g : Seed} {ε C : ℝ}

def breadth {n : ℕ} (s : Shape n) (k : ℕ) := 2*s.size+k^2*s.height

private theorem breadth_step (t : Shape m) (n k : ℕ) :
    breadth t k + cap m n k + (n+1) ≤ breadth (t.step n) k + (m+1) := by
  simp only [breadth,cap,Shape.size,Shape.height,Nat.mul_add,Nat.mul_one]
  omega

theorem bill_le (h : Rate g ε C) (he : 0 < ε) (hs : breadth s k ≤ W) :
    (Deck.bill g K k s:ℝ) + price C ε W * ((n+1:ℕ):ℝ) ≤ price C ε W * breadth s k := by
  have hW : 1 ≤ W := by
    have := s.positive
    unfold breadth at hs
    omega
  have hp := price_pos h.pos he hW
  have hp0 : 0 ≤ price C ε W := by linarith
  induction s with
  | base n =>
    rw [Deck.bill]
    have hn : n+1+1 ≤ breadth (.base n) k := by
      unfold breadth; rw [Shape.size]; omega
    have t := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hn) hp0
    rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one] at t
    rw [Nat.cast_ofNat]
    linarith
  | @step m t n ih =>
    have small : breadth t k ≤ W := by
      simp only [breadth,Shape.size,Shape.height,Nat.mul_add,Nat.mul_one] at hs ⊢
      omega
    have fit : cap m n k ≤ W := by
      have := t.width
      simp only [breadth,cap,Shape.size,Shape.height,Nat.mul_add,Nat.mul_one] at hs ⊢
      omega
    have x := ih small
    have y := fee_le (K := K) h he fit
    have z := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr (breadth_step t n k)) hp0
    rw [Deck.bill,Nat.cast_add]
    simp only [Nat.cast_add,Nat.cast_one,mul_add] at x y z ⊢
    linarith

def groupRate (C ε : ℝ) := (C+250)*(24:ℝ)^(2+ε)

theorem group_ok (h : Rate g ε C) (he : 0 < ε) (s : Shape n) :
    Machine.Enough g K s ⌊groupRate C ε * (s.size:ℝ)^(2+ε)⌋₊ := by
  intro k lim
  let W := 24*s.size
  have ht : 1 ≤ s.height := by cases s <;> simp [Shape.height]
  have low := s.width
  have inner : k^2 ≤ 8*s.size := (Nat.le_mul_of_pos_right _ ht).trans lim
  have total : breadth s k + cap n n k + 1 ≤ W := by
    unfold W breadth cap
    omega
  have x := bill_le (K := K) (s := s) (k := k) h he (show breadth s k ≤ W by omega)
  have y := fee_le (K := K) h he (show cap n n k ≤ W by omega)
  have w : 1 ≤ W := by omega
  have hp := price_pos h.pos he w
  have hp0 : 0 ≤ price C ε W := by linarith
  have z := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr total) hp0
  apply Nat.le_floor
  have cost : price C ε W * (W:ℝ) = groupRate C ε * (s.size:ℝ)^(2+ε) := by
    have ne : (W:ℝ) ≠ 0 := by exact_mod_cast (show W ≠ 0 by omega)
    rw [price,mul_assoc,← Real.rpow_add_one ne,show 1+ε+1=2+ε by ring]
    unfold W groupRate
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (Nat.cast_nonneg _),mul_assoc]
  rw [← cost,Nat.cast_add,Nat.cast_add,Nat.cast_ofNat]
  simp only [Nat.cast_add,Nat.cast_one,mul_add,mul_one] at z
  have nn := mul_nonneg hp0 (Nat.cast_nonneg (α := ℝ) (n+1))
  linarith

end
end FastLDMI.Blocking.Root
