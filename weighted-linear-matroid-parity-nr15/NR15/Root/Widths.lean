import NR15.Root.Scale

/-! The actual integer block widths, including small dimensions where
the rounded denominator exceeds the total row count. -/
set_option autoImplicit false
namespace NR15.Root.Short
open NR53 Real
variable {R G W n : ℕ} {x y : ℝ}

def splitCount (G : ℕ) := roof (roof (G^3))
def slice (R d : ℕ) := if R < d then 1 else R / d

noncomputable section

theorem roof_size (n : ℕ) (a : 0 < n) :
    √(n:ℝ) ≤ roof n ∧ (roof n:ℝ) ≤ 2*√(n:ℝ) := by
  have u := roof_pos n
  have b : ((roof n:ℝ)-1)^2 < n := by
    rw [← Nat.cast_one,← Nat.cast_sub (show 1 ≤ roof n from u)]
    exact_mod_cast roof_thin a
  have d : (roof n:ℝ)-1 ≤ √(n:ℝ) := (Real.le_sqrt (by
    have : (1:ℝ) ≤ roof n := by exact_mod_cast u
    linarith) (by positivity)).mpr b.le
  have one : (1:ℝ) ≤ √(n:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast a)
  refine ⟨Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩,by linarith⟩
  rw [pow_two]
  exact_mod_cast roof_sq n

theorem splits (hr : 1 < R) (hg : 0 < G) :
    (R:ℝ)^(ell (level R G)) ≤ splitCount G ∧
      (splitCount G:ℝ) ≤ 4*(R:ℝ)^(ell (level R G)) := by
  have power : (R:ℝ)^(ell (level R G)) = √(√((G:ℝ)^3)) := by
    rw [ell,show 3*level R G/4 = level R G * (3:ℕ) * (1/2) * (1/2:ℝ) by
      push_cast; ring,rpow_mul (by positivity),rpow_mul (by positivity),
      rpow_mul_natCast (by positivity),pow_level hr hg,← sqrt_eq_rpow,← sqrt_eq_rpow]
  rw [power,splitCount]
  obtain ⟨a,b⟩ := roof_size (G^3) (by positivity)
  obtain ⟨u,v⟩ := roof_size _ (roof_pos (G^3))
  rw [Nat.cast_pow] at a b
  have d : √(roof (G^3):ℝ) ≤ 2*√(√((G:ℝ)^3)) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,b.trans ?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith [Real.sqrt_nonneg ((G:ℝ)^3)]
  exact ⟨(Real.sqrt_le_sqrt a).trans u,by linarith⟩

theorem slice_pos (hr : 0 < R) (hn : 0 < n) : 0 < slice R n := by
  unfold slice
  split <;> [decide;exact Nat.div_pos (by omega) hn]

theorem slice_fit (hr : 1 < R) (hn : 0 < n) (hy : y ≤ 1)
    (l : (R:ℝ)^y ≤ n) (u : (n:ℝ) ≤ 16*(R:ℝ)^y) :
    (slice R n:ℝ) ≤ (R:ℝ)^(1-y) ∧ (R:ℝ)^(1-y) ≤ 32*slice R n := by
  have a := radix hr
  have r : 0 < R := by omega
  have b : (0:ℝ) < R := by positivity
  have p : (0:ℝ) < (R:ℝ)^y := by positivity
  have eq : (R:ℝ)^(1-y) * (R:ℝ)^y = R := by
    rw [← rpow_add b,sub_add_cancel,rpow_one]
  constructor
  · unfold slice
    split
    · simpa using Real.one_le_rpow a.le (sub_nonneg.mpr hy)
    apply le_of_mul_le_mul_right _ p
    rw [eq]
    exact (mul_le_mul_of_nonneg_left l (by positivity)).trans
      (by exact_mod_cast Nat.div_mul_le_self R n)
  have e : R ≤ 2 * slice R n * n := by
    have pos := slice_pos r hn
    have m := Nat.div_add_mod R n
    have sm := Nat.mod_lt R hn
    have mul := Nat.mul_le_mul_right n (show 1 ≤ slice R n from pos)
    rw [mul_comm n] at m
    rw [show 2 * slice R n * n = slice R n*n + slice R n*n by ring]
    by_cases lt : R < n
    · omega
    rw [slice,ite_eq_right lt] at mul ⊢
    omega
  apply le_of_mul_le_mul_right _ p
  rw [eq]
  calc
    _ ≤ (2:ℝ) * slice R n * n := by exact_mod_cast e
    _ ≤ 2 * slice R n * (16*(R:ℝ)^y) := mul_le_mul_of_nonneg_left u (by positivity)
    _ = _ := by ring

structure Sizes (R : ℕ) (x : ℝ) (n : ℕ) : Prop where
  pos : 0 < n
  range : 0 ≤ x ∧ x ≤ 1
  fits : (n:ℝ) ≤ (R:ℝ)^x
  covers : (R:ℝ)^x ≤ 32*n

theorem sizes (hr : 1 < R) (hn : 0 < n) (a : 0 ≤ y) (b : y ≤ 1)
    (l : (R:ℝ)^y ≤ n) (u : (n:ℝ) ≤ 16*(R:ℝ)^y) :
    Sizes R (1-y) (slice R n) :=
  ⟨slice_pos (by omega) hn,⟨by linarith,by linarith⟩,(slice_fit hr hn b l u).1,
    (slice_fit hr hn b l u).2⟩

end
end NR15.Root.Short
