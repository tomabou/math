import NR53.Observe

/-! A logarithmic accounting partition for W.4. These numbers are used
only in the proof. The program neither computes powers of the input nor
uses their digits as storage. -/
set_option autoImplicit false
namespace NR53

def layer (t : ℕ) : ℕ := if t = 0 then 0 else Nat.log 2 (t^32) + 1

theorem layer_mono {x y : ℕ} (h : x ≤ y) : layer x ≤ layer y := by
  by_cases hx : x = 0
  · simp [hx,layer]
  have hy : y ≠ 0 := by omega
  simp only [layer,hx,hy,ite_false]
  exact Nat.add_le_add_right (Nat.log_mono_right (Nat.pow_le_pow_left h _)) _

theorem layer_lt {x y : ℕ} (h : 32*y < 31*x) : layer y < layer x := by
  have hx : x ≠ 0 := by omega
  by_cases hy : y = 0
  · simp [hy,layer,hx]
  have hp : (32*y)^32 ≤ (31*x)^32 := Nat.pow_le_pow_left h.le _
  rw [Nat.mul_pow,Nat.mul_pow] at hp
  have le : y^32 * 2 ≤ x^32 := by
    apply Nat.le_of_mul_le_mul_left (c := 31^32) _ (by decide)
    calc
      31^32 * (y^32 * 2) = (31^32 * 2)*y^32 := by ring
      _ ≤ 32^32 * y^32 := Nat.mul_le_mul_right _ (by decide)
      _ ≤ _ := hp
  have hh := Nat.log_mono_right (b := 2) le
  rw [Nat.log_mul_base (by decide) (pow_ne_zero _ hy)] at hh
  simp only [layer,hx,hy,ite_false]
  omega

theorem layer_width {x y : ℕ} (h : layer x = layer y) : 31*x ≤ 32*y := by
  by_contra! bad
  exact (layer_lt bad).ne h.symm

theorem layer_bound {r x : ℕ} (h : x ≤ 2*r) : layer x ≤ 96 * logFactor r := by
  by_cases hx : x = 0
  · simp [layer,hx]
  have h₀ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (r+2)
  change r+2 < 2^(logFactor r + 1) at h₀
  have h₁ : x < 2^(logFactor r+2) := by
    rw [show logFactor r+2 = (logFactor r+1)+1 from rfl,pow_succ 2 (logFactor r+1)]
    omega
  have h₂ := Nat.pow_lt_pow_left h₁ (by decide : 32 ≠ 0)
  rw [← pow_mul] at h₂
  have h₃ := Nat.log_lt_of_lt_pow (pow_ne_zero _ hx) h₂
  have := logFactor_pos r
  rw [layer,ite_eq_right hx]
  omega

/-- A common width pays for at least twice the price growth charged to
the singletons omitted by a same-layer comparison solution. -/
theorem layer_payment {t s δ g : ℕ} (same : layer t = layer s) (gain : t*δ ≤ 16*g) :
    2*((t-s)*δ) ≤ g := by
  have hw := layer_width same
  have sl : 32*(t-s) ≤ t := by omega
  have le := Nat.mul_le_mul_right δ sl
  rw [Nat.mul_assoc] at le
  omega

end NR53
