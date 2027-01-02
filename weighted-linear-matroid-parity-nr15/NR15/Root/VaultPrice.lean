import NR15.Root.VaultSeen

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Vault
open NR53 NR15.Run Finset NR15.Root.Port
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.RangeCheck NR53.Skew Matrix Schur
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {M K B : Matrix I I F} {S T U Q R X W : Finset I}
    {e : I → ℕ} {χ : I → Bool} {i j k : I} {o : ℕ} {D D₀ D₁ : Factors F}
    {n m q r a b : ℕ} {A L C : Grid F} {s t : Stack} {ids js : Mem ℕ}
    {δ η ε : ℝ}
def sampling (ε : ℝ) (m q n : ℕ) :=
  ((m:ℝ) + q*Real.sqrt m) * (m:ℝ)^ε * n

def forming (ε : ℝ) (m q n : ℕ) :=
  sampling ε m q n + wideTime (9/4+ε) m n

theorem sampling_eq (h : 0 < m) :
    sampling ε m q n = narrowTime (2+ε) m q n := by
  have z : (0:ℝ) < m := by positivity
  have x : (q:ℝ)*Real.sqrt m = q/Real.sqrt m*m := by
    rw [div_mul_eq_mul_div,eq_div_iff (by positivity),mul_assoc,Real.mul_self_sqrt z.le]
  unfold sampling narrowTime wideTime
  rw [x,show (2:ℝ)+ε-1=1+ε by ring,Real.rpow_add z,Real.rpow_one]
  ring

theorem sampling_box (u : 0 < ε) (h : 0 < m) (v : m ≤ n) :
    (m:ℝ)*n ≤ sampling ε m q n ∧ (q:ℝ)*n ≤ sampling ε m q n := by
  have p : (1:ℝ) ≤ m := by exact_mod_cast h
  have z : (1:ℝ) ≤ Real.sqrt m := by simpa using Real.sqrt_le_sqrt p
  have x : (1:ℝ) ≤ (m:ℝ)^ε := Real.one_le_rpow p u.le
  have b : ((m:ℝ) + q * Real.sqrt m) * n ≤ sampling ε m q n :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) x) (by positivity)
  constructor
  · exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (by positivity)) (by positivity)) b
  exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_of_le (by positivity)
    (le_mul_of_one_le_right (by positivity) z)) (by positivity)) b

theorem form_box (h : 0 < m) :
    sampling ε m q n ≤ forming ε m q n ∧ wideTime (9/4+ε) m n ≤ forming ε m q n := by
  unfold forming sampling wideTime
  exact ⟨le_add_of_nonneg_right (by positivity),le_add_of_nonneg_left (by positivity)⟩

theorem covers {t : ℝ} (u : 0 < ε) (h : 0 < m) (v : m ≤ n)
    (x : sampling ε m q n ≤ t) :
    1 ≤ t ∧ (m:ℝ) ≤ t ∧ (q:ℝ) ≤ t ∧ (n:ℝ) ≤ t ∧
    (m:ℝ)*n ≤ t ∧ (q:ℝ)*n ≤ t ∧ (m:ℝ)*q ≤ t := by
  obtain ⟨b,c⟩ := sampling_box (q:=q) u h v
  have d := b.trans x
  have e := c.trans x
  have y : (1:ℝ) ≤ m := by exact_mod_cast h
  have z : (1:ℝ) ≤ n := by exact_mod_cast h.trans_le v
  have k := (le_mul_of_one_le_left (by positivity) y).trans d
  refine ⟨z.trans k,(le_mul_of_one_le_right (by positivity) z).trans d,
    (le_mul_of_one_le_right (by positivity) z).trans e,k,d,e,?_⟩
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr v) (by positivity)).trans e

end NR15.Root.Vault
