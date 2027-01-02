import NR15.Tier.Gap

/-! Converting the two actual time charges to a common 5/2 power. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Compare
open NR53 NR53.Doubling Finset NR15.Tier.Stream

theorem sum_le_length (a : Grid Bool) (n b : ℕ) :
    ∑ i ∈ range n, (near a b i + 1) ≤ length a b n :=
  sum_le_sum (fun _ _ => by omega)

theorem totalFee_le (a : Grid Bool) (n b : ℕ) :
    totalFee a n b ≤ (n:ℝ)*(length a b n*b : ℕ) := by
  have e := sum_le_length a n b
  unfold totalFee fee linkTime
  rw [← mul_sum,← sum_mul,Nat.cast_mul,← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr e) (by positivity)) (by positivity)

namespace Batch
variable {F : Type} [Field F] {x : Batch F} {R : ℕ}

theorem cap (h : x.Valid) (s : x.span ≤ R) (q : x.b*x.b ≤ R) :
    cost x.v x.n x.b ≤ 2*(R:ℝ)^(5/2:ℝ) := by
  have l : length x.v x.b x.n ≤ R := (Nat.le_add_left _ _).trans s
  have n := x.span_n.trans s
  have b : (x.b:ℝ) ≤ Real.sqrt R :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr (by rw [sq]; exact_mod_cast q)
  have p : (1:ℝ) ≤ R := by exact_mod_cast h.pos.trans_le s
  have u : (1:ℝ) ≤ Real.sqrt R := by
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by simpa using p)
  have e : (R:ℝ)^(5/2:ℝ) = (R:ℝ)*R*Real.sqrt R := by
    rw [show (5/2:ℝ) = (2:ℝ)+1/2 by norm_num,
      Real.rpow_add (zero_lt_one.trans_le p),← Real.sqrt_eq_rpow]
    norm_num [sq]
  rw [cost,e,two_mul]
  apply add_le_add
  · rw [← mul_assoc]
    exact le_trans (show (x.b:ℝ)*x.b*x.n ≤ (R:ℝ)*R from
      mul_le_mul (by exact_mod_cast q) (Nat.cast_le.mpr n) (by positivity) (by positivity))
      (le_mul_of_one_le_right (by positivity) u)
  · apply (totalFee_le _ _ _).trans
    rw [Nat.cast_mul,mul_assoc]
    gcongr

theorem rate_bound (h : x.Valid) (s : x.span ≤ R) (q : x.b*x.b ≤ R) :
    x.rate ≤ (2+64^3:ℕ)*(R:ℝ)^(5/2:ℝ) := by
  have p : (1:ℝ) ≤ R := by exact_mod_cast h.pos.trans_le s
  have u : (side x.horizon:ℝ) ≤ 64*(R:ℝ) := by
    exact_mod_cast (show side x.horizon ≤ 64*R by
      have := ceiling_le h.pos
      unfold side horizon
      omega)
  rw [rate,Nat.cast_add,add_mul,Nat.cast_ofNat]
  apply add_le_add (cap h s q)
  unfold charge
  have kt : (1:ℝ) ≤ side x.horizon := by
    exact_mod_cast (show 0 < side x.horizon from Nat.mul_pos (by decide) (Nat.zero_lt_of_lt x.cover))
  apply le_trans (Real.rpow_le_rpow_of_exponent_le kt (show exponent ≤ 5/2 by unfold exponent; norm_num))
  apply le_trans (Real.rpow_le_rpow (by positivity) u (by norm_num : (0:ℝ) ≤ 5/2))
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have z := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 64)
    (by norm_num : (5/2:ℝ) ≤ 3)
  norm_num at z ⊢

theorem paid_bounded [DecidableEq F] {I : Type*} (y : I → Batch F) (D : I → ℕ)
    (h : ∀ i, (y i).Valid) (s : ∀ i, (y i).span ≤ D i) (q : ∀ i, (y i).b*(y i).b ≤ D i) :
    Paid F (fun i => (y i).raw) (fun i => (y i).output) (fun i => (D i:ℝ)^(5/2:ℝ)) :=
  (paid h).grow (2+64^3) (fun i => rate_bound (h i) (s i) (q i))

end Batch
end NR15.Tier.Compare
