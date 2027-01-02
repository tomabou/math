import NR15.Flag.JournalCopies

/-! Amortized cost at each depth of the standard interval decomposition. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Journal
open NR53 NR15.Run Roster Finset Lane Dyad
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w h : ℕ}
    {δ : ℝ} {ι D : Type*} {T : ι → ℝ}
    {S : Finset D}

variable {x : Book F} {r : ℕ} {mass : ℕ → ℕ}

def layer (δ : ℝ) (x : Book F) (n r c : ℕ) (mass : ℕ → ℕ) :=
  dues δ x n r c (depth x) (2*r) (∑ t ∈ range (depth x), mass t)

theorem layer_nonneg (δ : ℝ) (x : Book F) (n r c : ℕ) (mass : ℕ → ℕ) :
    0 ≤ layer δ x n r c mass := by
  obtain ⟨q,t,v⟩ := factors δ x n r c
  unfold layer dues
  positivity

theorem bill_layer (u : Permit x n r c mass) (d : 0 < w) :
    ∑ k ∈ range (depth x / w), cost δ x n r c mass w k ≤ layer δ x n r c mass := by
  let m := depth x / w
  have p := copies u d (K:=range m) (fun _ v => at_width d (mem_range.mp v))
  have e : w*m ≤ depth x := Nat.mul_div_le _ _
  have a : (∑ _ ∈ range m, w) ≤ depth x := by
    rw [sum_const,card_range,smul_eq_mul,mul_comm]; exact e
  have b : (∑ k ∈ range m, ∑ j ∈ range w, mass (w*k+j)) ≤ ∑ t ∈ range (depth x), mass t := by
    rw [mass_sum]
    exact sum_le_sum_of_subset (range_mono e)
  obtain ⟨q,t,v⟩ := factors δ x n r c
  unfold cost fee layer dues
  simp only [sum_add_distrib,← mul_sum,← Nat.cast_sum]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr a) q)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr p) t))
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr b) v)

end NR15.Flag.Journal
