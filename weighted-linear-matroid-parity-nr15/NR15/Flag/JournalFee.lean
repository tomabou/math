import NR15.Flag.JournalPay

/-! Separate the fee into a multiple of the width, a multiple of the
number of selected copies, and a multiple of the local side mass. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Journal
open NR53 NR15.Run Roster Finset Lane Dyad
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w h : ℕ}
    {δ : ℝ} {ι D : Type*} {T : ι → ℝ}
    {S : Finset D}

variable {x : Book F} {r : ℕ}
def labour (x : Book F) (r : ℕ) :=
  3 * Merge.price r + (exponent x+1:ℝ)*(2*r)
def factor (δ : ℝ) (x : Book F) (r : ℕ) :=
  ((exponent x:ℝ)+1)*(min (probes x).1 r:ℝ)^δ
def copy (δ : ℝ) (x : Book F) (r c : ℕ) :=
  factor δ x r * (probes x).1 * (9*c + 5:ℝ)
def side (δ : ℝ) (x : Book F) (n r : ℕ) :=
  factor δ x r * (16*n*allowance x)
def dues (δ : ℝ) (x : Book F) (n r c w a p : ℕ) :=
  labour x r * w + copy δ x r c * a + side δ x n r * p
def count (x : Book F) (w k : ℕ) := (targets (x,w,k)).1
def fee (δ : ℝ) (x : Book F) (n r c w k p : ℕ) :=
  dues δ x n r c w (count x w k) p

theorem factors (δ : ℝ) (x : Book F) (n r c : ℕ) :
    0 ≤ labour x r ∧ 0 ≤ copy δ x r c ∧ 0 ≤ side δ x n r := by
  unfold labour Merge.price copy side factor
  exact ⟨by positivity,by positivity,by positivity⟩

theorem reserve (d : 0 < w) :
    Merge.price r * (2*w+1:ℝ) ≤ fee δ x n r c w k p := by
  have a : (1:ℝ) ≤ w := Nat.one_le_cast.mpr d
  have b := (factors δ x n r c).2
  have g : 0 ≤ Merge.price r := zero_le_one.trans (Merge.floor _)
  unfold fee dues labour
  have f : (2*w+1:ℝ) ≤ 3*w := by linarith
  apply (mul_le_mul_of_nonneg_left f g).trans
  rw [← mul_assoc,mul_comm (Merge.price r) 3,add_mul]
  exact (((le_add_of_nonneg_right (by positivity)).trans
    (le_add_of_nonneg_right (mul_nonneg b.1 (Nat.cast_nonneg _)))).trans
      (le_add_of_nonneg_right (mul_nonneg b.2 (Nat.cast_nonneg _))))

theorem height (d : 0 < w) :
    (w:ℝ) ≤ fee δ x n r c w k p := by
  apply le_trans _ (reserve d)
  exact (by linarith [Nat.cast_nonneg (α:=ℝ) w] : (w:ℝ) ≤ 2*w+1).trans
    (le_mul_of_one_le_left (by positivity) (Merge.floor _))

theorem floor (d : 0 < w) : 1 ≤ fee δ x n r c w k p :=
  (Nat.one_le_cast.mpr d).trans (height d)

theorem basic (h : Shape x n r) (d : 0 < w) (e : w*k+w ≤ depth x) :
    Dyad.bill (menu (x,w,k)) ≤ fee δ x n r c w k p ∧
      Merge.price (count x w k) ≤ fee δ x n r c w k p := by
  have a := h.rows_le (w*k) (by omega)
  have l := (fewer x w k).trans a
  constructor
  · apply le_trans _ (reserve d)
    apply mul_le_mul_of_nonneg_right _ (by dsimp [menu]; positivity)
    change ((listAt x (w*k)).1:ℝ)+1 ≤ Merge.price r
    apply le_trans _ (le_mul_of_one_le_right (Nat.cast_nonneg (r+2))
      (le_add_of_nonneg_left (Nat.cast_nonneg (logFactor r))))
    exact_mod_cast show (listAt x (w*k)).1+1 ≤ r+2 by omega
  apply le_trans _ (reserve d)
  apply le_trans _ (le_mul_of_one_le_right (zero_le_one.trans (Merge.floor _))
    (le_add_of_nonneg_left (show 0 ≤ (2:ℝ)*w by positivity)))
  unfold Merge.price
  exact mul_le_mul (Nat.cast_le.mpr (Nat.add_le_add_right l _))
    (add_le_add_left (Nat.cast_le.mpr (logFactor_mono l)) _) (by positivity) (by positivity)

end NR15.Flag.Journal
