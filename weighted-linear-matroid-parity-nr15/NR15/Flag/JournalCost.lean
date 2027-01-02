import NR15.Flag.JournalTurn

/-! Full cost of all time widths. No knowledge of future retirement
or of the mass of any witness is used in selecting the next action. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Journal
open NR53 NR15.Run Roster Finset Lane Dyad
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w h : ℕ}
    {δ : ℝ} {ι D : Type*} {T : ι → ℝ}
    {S : Finset D}
open scoped Classical
variable {e : Bool} {x : Book F} {r q : ℕ} {mass : ℕ → ℕ} {G : Grid F}

def price (δ : ℝ) (x : Book F) (n r c : ℕ) (mass : ℕ → ℕ) (e : Bool) (q w : ℕ) :=
  1 + if fires (depth x) e w q then cost δ x n r c mass w (job (depth x) e w q) else 0
def hour (δ : ℝ) (x : Book F) (n r c : ℕ) (mass : ℕ → ℕ) (e : Bool) (q : ℕ) :=
  ∑ l ∈ range (limit x), price δ x n r c mass e q (2^l)
def total (δ : ℝ) (x : Book F) (n r c : ℕ) (mass : ℕ → ℕ) :=
  1 + (limit x:ℝ) * (depth x + layer δ x n r c mass)

theorem price_one (d : 0 < w) : 1 ≤ price δ x n r c mass e q w := by
  unfold price
  apply le_add_of_nonneg_right
  split
  · exact zero_le_one.trans (floor d)
  exact le_rfl

theorem limit_le : (limit x:ℝ) ≤ hour δ x n r c mass e q := by
  unfold hour
  apply le_trans _ (sum_le_sum (fun i _ => price_one (by positivity : 0 < 2^i)))
  simp

theorem hour_one : 1 ≤ hour δ x n r c mass e q :=
  (Nat.one_le_cast.mpr (Nat.succ_pos _)).trans limit_le

theorem total_one : 1 ≤ total δ x n r c mass :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _)
    (layer_nonneg ..)))

theorem paid_hours (u : Permit x n r c mass) :
    ∑ q ∈ range (depth x), hour δ x n r c mass e q ≤ total δ x n r c mass := by
  unfold hour total
  rw [sum_comm]
  apply le_trans _ (le_add_of_nonneg_left zero_le_one)
  have b (l : ℕ) : ∑ q ∈ range (depth x), price δ x n r c mass e q (2^l) ≤
      depth x + layer δ x n r c mass := by
    have p : 0 < 2^l := by positivity
    unfold price
    rw [sum_add_distrib,whole (e:=e) p (cost δ x n r c mass (2^l))]
    simpa using add_le_add (le_refl (depth x:ℝ)) (bill_layer (δ:=δ) u p)
  simpa [mul_add] using (sum_le_sum (s:=range (limit x)) (fun l _ => b l))

end NR15.Flag.Journal
