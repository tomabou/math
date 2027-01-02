import NR15.Tier.PrimeFrame
/-! The first basis is fixed. Its complete materialization needs
a single ordinary dictionary, with a dense rectangular budget. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Digit.Prime
open NR53 NR53.Phys NR53.Skew NR53.Front NR53.Wedge NR53.Branched
open NR53.Phase NR53.Ordinary NR53.Packing Finset Matrix
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {r p n h : ℕ}
  {J : Selection p} {S : Selection r} {A B : Mat F r p}
  {L : Prices r h} {c : Fin p → ℤ}

variable {σ : ℝ}
def fee (σ : ℝ) (t : Stage F) := 8 * rate σ 0 t.rows t.pairs

theorem covers (s : 1 ≤ σ) (t : Stage F) :
    ((t.rows:ℝ)+1)*(2*(t.pairs:ℝ)+1) ≤ fee σ t ∧
    wideTime (σ+1) t.rows (t.rows+2*t.pairs) ≤ fee σ t ∧
    (↑(2*(t.pairs+t.rows):ℕ):ℝ) ≤ fee σ t := by
  have e : t.rows ≤ 2*t.pairs := by
    have := t.bounds
    unfold Stage.rows Stage.pairs
    omega
  have a : 1 ≤ (t.rows:ℝ) := by exact_mod_cast t.bounds.2.1
  have b : 1 ≤ (t.pairs:ℝ) := by exact_mod_cast t.bounds.2.2.2.1
  have c : (t.rows:ℝ) ≤ 2*(t.pairs:ℝ) := by exact_mod_cast e
  have d := Real.self_le_rpow_of_one_le a s
  have m : (t.rows:ℝ)*t.pairs ≤ (t.rows:ℝ)^σ*t.pairs := by gcongr
  have p := Real.one_le_rpow a (zero_le_one.trans s)
  unfold fee rate wideTime
  rw [pow_zero,mul_one,add_sub_cancel_right]
  push_cast
  refine ⟨?_,?_,?_⟩
  · have q := mul_le_mul (by linarith : (t.rows:ℝ)+1 ≤ 2*t.rows)
      (by linarith : (2:ℝ)*t.pairs+1 ≤ 3*t.pairs) (by positivity) (by positivity)
    linarith [mul_nonneg (by positivity : 0 ≤ (t.rows:ℝ)) (by positivity : 0 ≤ (t.pairs:ℝ))]
  · exact (mul_le_mul_of_nonneg_left (by linarith : (t.rows:ℝ)+2*t.pairs ≤ 8*t.pairs)
      (by positivity : 0 ≤ (t.rows:ℝ)^σ)).trans_eq (by ring)
  linarith [le_mul_of_one_le_left (by positivity : 0 ≤ (t.pairs:ℝ)) p]

theorem budget (s : 1 ≤ σ) : Budget (fee σ (F:=F)) :=
  fun t => (one_le_mul_of_one_le_of_one_le (by simp) (by simp)).trans (covers s t).1

theorem count_le (s : 1 ≤ σ) (t : Stage F) :
    (t.rows:ℝ) ≤ fee σ t ∧ (t.pairs:ℝ) ≤ fee σ t := by
  have h := (covers s t).2.2
  exact ⟨le_trans (by norm_cast;omega) h,le_trans (by norm_cast;omega) h⟩

theorem allowance (s : 1 ≤ σ) (d : ℕ) (t : Stage F) :
    fee σ t ≤ (↑(8*Digit.scale σ 6 d:ℕ):ℝ) * t.bill σ d := by
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((rate_mono t.bounds.2.1 le_rfl (Nat.zero_le d)).trans
    (Stage.task_rate (zero_le_one.trans s) d t)) (by norm_num)

theorem dense (s : 5/4 < σ) :
    Dense F (σ+1) (fun t : Stage F => (origin t).1.rows)
      (fun t => spanSize (origin t).1) := by
  refine ⟨?_,by linarith,fun t => t.bounds.2.1,fun _ => Nat.le_add_right ..⟩
  rw [show σ+1=9/4+(σ-5/4) by ring]
  exact square_product F _ (by linarith)

end NR15.Digit.Prime
