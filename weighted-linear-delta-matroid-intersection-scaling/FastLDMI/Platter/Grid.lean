import FastLDMI.Global.Join.Factors

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Platter
open Global
noncomputable section
variable {K : Type} [Field K]
    {N M R γ b c t n f : ℕ} {ε : ℝ}

/-! The two short dimensions have the same length. Select a fixed
integral multiplication program by comparing powers of the dimensions. -/
open OAI.LinearAlgebra.MatrixExponent
namespace Grid

theorem curve {x : ℝ} (l : 0 ≤ x) (u : x ≤ 1) :
    Rectangle.U 1 x x ≤ max (1+x+7/80) (1/2+2*x) := by
  unfold Rectangle.U
  rw [if_pos (le_min u le_rfl),Rectangle.benchmark,max_eq_left (by nlinarith)]
  rcases l.eq_or_lt with p|p
  · subst x
    norm_num
  have b : ((1+x)*x-1*x)^2 / (4*1*x*x) = x^2/4 := by field_simp; ring
  rw [b]
  rcases le_total x (47/80) with h|h
  · exact le_max_of_le_left (by nlinarith)
  exact le_max_of_le_right (by nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr u)])

variable {r j g w : ℕ}

def width (r j : ℕ) : ℝ := (j:ℝ)/r

theorem width_range (p : 0 < r) (h : j ≤ r) : 0 ≤ width r j ∧ width r j ≤ 1 := by
  unfold width
  exact ⟨by positivity,div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)⟩

theorem compare (p : 0 < r) :
    (b:ℝ) ≤ (N:ℝ)^width r j ↔ b^r ≤ N^j := by
  rw [← Real.rpow_le_rpow_iff (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (show 0 < (r:ℝ) by positivity),← Real.rpow_mul (Nat.cast_nonneg _),width,
    div_mul_cancel₀ _ (by positivity),Real.rpow_natCast,Real.rpow_natCast]
  norm_cast

def choose (r N b : ℕ) := do
  let u ← Pulse.invoke (MM.Bank.repeated b r)
  Pulse.invoke (MM.Bank.seek r u 1 N)

theorem choose_time (r N b : ℕ) : (choose r N b).time ≤ 12+15*r := by
  simp only [choose,Pulse.bind_time,Pulse.invoke_time,Pulse.invoke_val,MM.Bank.repeated_eq]
  have := MM.Bank.seek_cost r (b^r) 1 N
  omega

theorem choose_ok (p : 0 < r) (h : b ≤ N) (a : 0 < b) :
    let x := width r (choose r N b).val.val
    (b:ℝ) ≤ (N:ℝ)^x ∧ (N:ℝ)^x ≤ (b:ℝ)*(N:ℝ)^(1/(r:ℝ)) := by
  have z : 0 < (N:ℝ) := by exact_mod_cast a.trans_le h
  simp only [choose,Pulse.bind_val,Pulse.invoke_val,MM.Bank.repeated_eq]
  have s := MM.Bank.seek_spec r (b^r) 1 N (by rw [one_mul]; exact Nat.pow_le_pow_left h _)
  simp only [one_mul] at s
  let j := (MM.Bank.seek r (b^r) 1 N).value.val
  refine ⟨(compare p).mpr s.1,?_⟩
  by_cases y : 0 < j
  · have t := lt_of_not_ge (mt (compare (b:=b) (N:=N) (j:=j-1) p).mp (s.2 y).not_ge)
    have k : width r j = width r (j-1)+1/(r:ℝ) := by
      unfold width
      rw [← add_div,← Nat.cast_one (R:=ℝ),← Nat.cast_add,Nat.sub_add_cancel y]
    rw [k,Real.rpow_add z]
    exact mul_le_mul_of_nonneg_right t.le (by positivity)
  have q : j = 0 := by omega
  change (N:ℝ)^width r j ≤ _
  rw [q,width,Nat.cast_zero,zero_div,Real.rpow_zero]
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ b from a))
    (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N from a.trans_le h)) (by positivity))

end Grid

end
end FastLDMI.Platter
