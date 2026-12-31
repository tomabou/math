import Rank2.FastSpec

/-! Uniform real-power budgets for nonnegative integer work counts.
The parameter can include both the size and the particular programs
selected for a given input shape. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal

def Growth {α : Type} (L : α → ℕ) (s : ℝ) (w : α → ℕ) :=
  ∃ D : ℝ, 0 < D ∧ ∀ a, (w a : ℝ) ≤ D*((1+L a : ℕ) : ℝ)^s

namespace Growth
variable {α : Type} {L f g : α → ℕ} {s t : ℝ}

theorem one (L : α → ℕ) : Growth L 1 L := by
  refine ⟨1,by norm_num,fun a => ?_⟩
  rw [Real.rpow_one,one_mul]
  exact_mod_cast Nat.le_add_left (L a) 1

theorem const (L : α → ℕ) (k : ℕ) : Growth L 0 (fun _ => k) := by
  refine ⟨k+1,by positivity,fun _ => ?_⟩
  rw [Real.rpow_zero,mul_one]
  linarith

theorem mul (hf : Growth L s f) (hg : Growth L t g) :
    Growth L (s+t) (fun a => f a * g a) := by
  obtain ⟨D,hD,hd⟩ := hf
  obtain ⟨E,hE,he⟩ := hg
  refine ⟨D*E,by positivity,fun a => ?_⟩
  rw [Nat.cast_mul,Real.rpow_add (by positivity),mul_mul_mul_comm]
  exact mul_le_mul (hd a) (he a) (by positivity) (by positivity)

theorem add (hf : Growth L s f) (hg : Growth L s g) :
    Growth L s (fun a => f a + g a) := by
  obtain ⟨D,hD,hd⟩ := hf
  obtain ⟨E,hE,he⟩ := hg
  refine ⟨D+E,by positivity,fun a => ?_⟩
  rw [Nat.cast_add,add_mul]
  exact add_le_add (hd a) (he a)

theorem lift (hf : Growth L s f) (h : s ≤ t) : Growth L t f := by
  obtain ⟨D,hD,hd⟩ := hf
  refine ⟨D,hD,fun a => (hd a).trans (mul_le_mul_of_nonneg_left ?_ hD.le)⟩
  exact Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (Nat.le_add_right 1 (L a))) h

theorem mono (hf : Growth L s f) (h : ∀ a, g a ≤ f a) : Growth L s g := by
  obtain ⟨D,hD,hd⟩ := hf
  exact ⟨D,hD,fun a => (Nat.cast_le.mpr (h a)).trans (hd a)⟩

theorem left (hf : Growth L s f) (k : ℕ) :
    Growth L s (fun a => k * f a) := by
  simpa only [zero_add] using (const L k).mul hf

theorem right (hf : Growth L s f) (k : ℕ) :
    Growth L s (fun a => f a * k) := by
  simpa only [add_zero] using hf.mul (const L k)

theorem plus (hf : Growth L s f) (hs : 0 ≤ s) (k : ℕ) :
    Growth L s (fun a => f a + k) := hf.add ((const L k).lift hs)

theorem pre (hf : Growth L s f) (hs : 0 ≤ s) (k : ℕ) :
    Growth L s (fun a => k + f a) := ((const L k).lift hs).add hf

theorem scale {D : ℝ} (hD : 0 < D) (hs : 0 ≤ s) (hf : Growth L 1 f)
    (h : ∀ a, (g a : ℝ) ≤ D*(f a : ℝ)^s) : Growth L s g := by
  obtain ⟨C,hC,hc⟩ := hf
  refine ⟨D*C^s,by positivity,fun a => (h a).trans ?_⟩
  have ha := hc a
  rw [Real.rpow_one] at ha
  have hn := Real.rpow_le_rpow (by positivity) ha hs
  rw [Real.mul_rpow hC.le (by positivity)] at hn
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hn hD.le

end Growth
end Rank2.Internal
