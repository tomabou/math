import Rank2.Large.Kernels
import Rank2.Integral

/-! Construction of the uniform kernel bounds from integral tensor
formulae. The only source of fast multiplication is Rank2.MM. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open MM

private theorem side_one {n : ℕ} : side n 1 = n := by simp [side]

private theorem side_half {q k j : ℕ} (hq : 1 ≤ q) (hj : 2*j ≤ k) :
    q^j ≤ side (q^k) (1/2) := by
  have hp : (1:ℝ) ≤ q := by exact_mod_cast hq
  apply Nat.cast_le (α := ℝ) |>.mp
  apply le_trans _ (Nat.le_ceil _)
  rw [Nat.cast_pow,Nat.cast_pow,← Real.rpow_natCast_mul (by positivity),
    ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hp (by
    have : (2:ℝ)*j ≤ k := by exact_mod_cast hj
    linarith)

private theorem lift {D a : ℝ} {q k z w : ℕ}
    (hq : 1 ≤ q) (hD : D ≤ q) (he : (k:ℝ)*a ≤ z+1)
    (hw : (w:ℝ) ≤ D*((q^k : ℕ):ℝ)^a) : w ≤ q^(z+2) := by
  have hp : (1:ℝ) ≤ q := by exact_mod_cast hq
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [show z+2 = z+1+1 from rfl,pow_succ',Nat.cast_mul,Nat.cast_pow]
  rw [Nat.cast_pow,← Real.rpow_natCast_mul (by positivity)] at hw
  refine hw.trans (mul_le_mul hD ?_ (by positivity) (by positivity))
  rw [← Real.rpow_natCast,Nat.cast_add,Nat.cast_one]
  exact Real.rpow_le_rpow_of_exponent_le hp he

theorem thin_family : ∃ Q, ∀ q ≥ Q, Thin q := by
  obtain ⟨C,hC,h⟩ := thin (ε := 1/4096) (by norm_num)
  refine ⟨C,?_⟩
  intro q hq k j hk hj I J S _ _ _ hi hu hs
  have hp : 1 ≤ q := by omega
  obtain ⟨m,w,hm,hw⟩ := h (q^k) (pow_pos hp _) I J S
    (by rwa [side_one]) (by rwa [side_one]) (hs.trans (side_half hp hj))
  refine ⟨m,hm.weaken (lift hp (by exact_mod_cast hq) ?_ hw) ?_⟩
  · have : (k:ℝ) ≤ 4096 := by exact_mod_cast hk
    push_cast; linarith
  · rw [pow_succ']; exact Nat.mul_le_mul_right _ hq

theorem square_family : ∃ Q, ∀ q ≥ Q, Square q := by
  obtain ⟨C,hC,h⟩ := square (ε := 1/4096) (by norm_num)
  refine ⟨C,?_⟩
  intro q hq k z hk hz I J S _ _ _ hi hu hs
  have hp : 1 ≤ q := by omega
  obtain ⟨m,w,hm,hw⟩ := h (q^k) (pow_pos hp _) I J S
    (by rwa [side_one]) (by rwa [side_one]) (by rwa [side_one])
  refine ⟨m,hm.weaken (lift hp (by exact_mod_cast hq) ?_ hw) ?_⟩
  · have : (k:ℝ) ≤ 4096 := by exact_mod_cast hk
    have : (9:ℝ)*k ≤ 4*z := by exact_mod_cast hz
    linarith
  · rw [pow_succ']; exact Nat.mul_le_mul_right _ hq

theorem elimination_family : ∃ Q C, ∀ q ≥ Q, Eliminate q C := by
  obtain ⟨C,D,hD,h⟩ := Elim.speed_of_square (s := 9/4 + 1/4096) (by norm_num)
    (square (by norm_num))
  refine ⟨⌈D⌉₊+1,C,?_⟩
  intro q hq k z hk hz I J _ _ hi hj
  have hp : 1 ≤ q := by omega
  have hq' : D ≤ q := (Nat.le_ceil D).trans (Nat.cast_le.mpr (by omega))
  obtain ⟨m,w,hm,hw⟩ := h (q^k) (pow_pos hp _) I J hi hj
  have he : (k:ℝ)*(9/4+1/4096) ≤ z+1 := by
    have : (k:ℝ) ≤ 4096 := by exact_mod_cast hk
    have : (9:ℝ)*k ≤ 4*z := by exact_mod_cast hz
    linarith
  refine ⟨m,?_⟩
  intro K _ _ g b A ha
  obtain ⟨r,P,hr,hP⟩ := hm _ g b A ha
  exact ⟨r,P,hr.weaken (lift hp hq' he hw) le_rfl,hP⟩

end Rank2.Large
