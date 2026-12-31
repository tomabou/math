import Rank2.Forest.ExposureInitialize
import Rank2.Internal.Work

/-! Shape-independent bounds on the alphabet, the number of
coefficient rows, and the number of dense refreshes. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose.Device
open Internal Internal.Cut Play Polynomial
open Internal.Bridge (size frames)
open scoped Classical
variable {α : Type} {L m k w r N H h j : α → ℕ} {ε : ℝ}

theorem count_eq (m : ℕ) :
    count m = (19*m + Fintype.card (Pattern 6))*Fintype.card (Slot 6) := by
  unfold count Key
  rw [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]

def density (p q : ℕ) := 1 + (19+p)*q

theorem density_bound (p q m : ℕ) :
    width ((19*m+p)*q) ≤ density p q * width m := by
  unfold density width
  nlinarith [Nat.zero_le (p*q*m)]

def intensity := density (Fintype.card (Pattern 6)) (Fintype.card (Slot 6))

theorem count_bound (m : ℕ) : width (count m) ≤ intensity * width m := by
  rw [count_eq]
  exact density_bound _ _ _

def scale (a : ℕ) := a*intensity+(degree+1)+6

theorem wide {m d a : ℕ} (h : scale a * width m ^ 2 ≤ d) :
    6 ≤ d ∧ Enough d ∧ a * width (count m) ≤ d := by
  have h₁ : 1 ≤ width m := Nat.le_add_right .. 
  have h₂ : width m ≤ width m^2 := by
    rw [sq]; exact Nat.le_mul_of_pos_left _ h₁
  have h₃ := h₁.trans h₂
  have he : scale a ≤ d := (Nat.le_mul_of_pos_right _ h₃).trans h
  have hf : degree+1 ≤ scale a := by
    unfold scale; exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  refine ⟨(Nat.le_add_left ..).trans he,hf.trans he,?_⟩
  calc
    _ ≤ a * (intensity*width m) := Nat.mul_le_mul_left _ (count_bound _)
    _ ≤ a * intensity * width m ^ 2 := by rw [←mul_assoc]; exact Nat.mul_le_mul_left _ h₂
    _ ≤ scale a * width m ^ 2 := Nat.mul_le_mul_right _
      ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
    _ ≤ d := h

theorem count_growth (m : α → ℕ) : Growth m 1 (fun a => count (m a)) := by
  simp only [count_eq]
  exact (((Growth.one m).left 19).plus (by norm_num) (Fintype.card (Pattern 6))).right _

theorem time_div (m : ℕ) : 12*m / frames m ≤ 12*(frames m + 2) := by
  apply Nat.div_le_of_le_mul
  have he : width m < (frames m + 1)*(frames m + 1) := Nat.lt_succ_sqrt _
  unfold width at he
  nlinarith

theorem time_growth (m : α → ℕ) :
    Growth m (1/2) (fun a => 12*m a / frames (m a)) :=
  (((Bridge.frame_growth m).plus (by norm_num) 2).left 12).mono (fun _ => time_div _)

end Rank2.Expose.Device

