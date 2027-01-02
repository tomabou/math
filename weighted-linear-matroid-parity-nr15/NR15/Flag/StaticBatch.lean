import NR15.Flag.StaticCopies

/-! At a fixed time scale, the full scan is paid for at most once
per stage. Each persistent copy pays two layer charges. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Static
open NR53 NR15.Run Finset Dyad
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w h r : ℕ}
    {δ : ℝ} {ι D : Type*} {T : ι → ℝ}


variable {x : Book F} {z : Page F}

def weight (x : Book F) := ∑ t ∈ range (depth x), mass x t
def layer (δ : ℝ) (x : Book F) (r : ℕ) :=
  scanFee r (depth x) + ((↑(2*r:ℕ):ℝ) + 2 * weight x + depth x) * rate δ x r

theorem layer_nonneg (δ : ℝ) (x : Book F) (r : ℕ) :
    0 ≤ layer δ x r := by
  unfold layer scanFee rate Loom.factor
  positivity

theorem bill_layer (u : Permit x r) (d : 0 < w) :
    ∑ k ∈ range (depth x / w), cost δ x r w k ≤ layer δ x r := by
  let m := depth x / w
  have p := copies u d (K:=range m) (fun _ v => at_width d (mem_range.mp v))
  have e : w*m ≤ depth x := Nat.mul_div_le _ _
  have a : (∑ _ ∈ range m, w) ≤ depth x := by
    rw [sum_const,card_range,smul_eq_mul,mul_comm]; exact e
  have b : (∑ k ∈ range m, issue x w k) ≤ weight x := by
    unfold issue weight
    rw [mass_sum]
    exact sum_le_sum_of_subset (range_mono e)
  unfold cost layer scanFee
  rw [sum_add_distrib,← mul_sum,← sum_mul,sum_add_distrib,sum_add_distrib,← mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (mul_le_mul_of_nonneg_right (add_le_add (add_le_add ?_ ?_) ?_)
      (by unfold rate Loom.factor; positivity))
  · exact_mod_cast a
  · exact_mod_cast p
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast b) (by norm_num)
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (Nat.div_le_self _ _)

end NR15.Flag.Static
