import NR15.Flag.StaticPanel

/-! The allowance for one time span uses only the overall width
and a linear sum of the actual port changes it contains. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Static
open NR53 NR15.Run Finset Dyad
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w h r : ℕ}
    {δ : ℝ} {ι D : Type*} {T : ι → ℝ}


variable {x : Book F} {z : Page F}

structure Permit (x : Book F) (r : ℕ) where
  census : Census x
  period : ∀ i, Period (live x i)
  few : ∃ R : Finset ℕ, R.card ≤ r ∧ ∀ i t, live x i t → i ∈ R
  rows : ∀ t < depth x, (listAt x t).1 ≤ r

def rate (δ : ℝ) (x : Book F) (r : ℕ) :=
  (logFactor r + 1:ℝ) *
    (9 * (((probes x).1 + depth x + 1:ℕ):ℝ) * Loom.factor δ (depth x))

def scanFee (r w : ℕ) := (3:ℝ) * (r+1:ℝ)*w
def issue (x : Book F) (w k : ℕ) := ∑ t ∈ range w, mass x (w*k+t)
def cost (δ : ℝ) (x : Book F) (r w k : ℕ) :=
  scanFee r w + ((count x w k:ℝ) + 2 * issue x w k + 1)*rate δ x r

variable (u : Permit x r) (d : 0 < w) (g : w*k+w ≤ depth x)

theorem rate_one (e : 0 < δ) (x : Book F) (r : ℕ) : 1 ≤ rate δ x r :=
  one_le_mul_of_one_le_of_one_le (by simp)
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (by simp; positivity)) (Loom.factor_one e _))

theorem include_scan (δ : ℝ) (x : Book F) (r w k : ℕ) :
    scanFee r w ≤ cost δ x r w k :=
  le_add_of_nonneg_right (by unfold rate Loom.factor; positivity)

include d in
theorem floor (δ : ℝ) (x : Book F) (r k : ℕ) : 1 ≤ cost δ x r w k := by
  apply le_trans _ (include_scan δ x r w k)
  unfold scanFee
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (by simp)) (Nat.one_le_cast.mpr d)

include u d g
theorem count_le : count x w k ≤ r :=
  (Dyad.size _).trans (u.rows _ (by omega : w*k < depth x))

theorem scan_pick : Dyad.bill (menu (x,w,k)) ≤ scanFee r w := by
  have t : ((listAt x (w*k)).1 : ℝ) ≤ r := Nat.cast_le.mpr (u.rows _ (by omega))
  have h : 1 ≤ (w:ℝ) := Nat.one_le_cast.mpr d
  change ((listAt x (w*k)).1+1:ℝ)*(2*w+1) ≤ 3*(r+1:ℝ)*w
  nlinarith

theorem scan_panel : setup (x,w,k) (targets (x,w,k)) ≤ scanFee r w := by
  have t : (count x w k : ℝ) ≤ r := Nat.cast_le.mpr (count_le u d g)
  have h : 1 ≤ (w:ℝ) := Nat.one_le_cast.mpr d
  change (w+1:ℝ)*(count x w k+1:ℝ) ≤ 3*(r+1:ℝ)*w
  nlinarith [Nat.cast_nonneg (α:=ℝ) r]

end NR15.Flag.Static
