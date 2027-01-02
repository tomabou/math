import NR15.Flag.StaticPrice

/-! Charge both the compact products and the sparse additions to
the same allowance. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Static
open NR53 NR15.Run Finset Dyad
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w h r : ℕ}
    {δ : ℝ} {ι D : Type*} {T : ι → ℝ}


variable {x : Book F} {z : Page F}

variable (u : Permit x r) (d : 0 < w) (g : w*k+w ≤ depth x)

include u d g
theorem charge (e : 0 < δ) :
    Loom.totalCost δ (input (x,w,k)) ≤ cost δ x r w k := by
  have a := count_le u d g
  have h : Loom.rows (input (x,w,k)) ≤ r := a
  have p : Loom.steps (input (x,w,k)) ≤ depth x := by
    change w ≤ depth x
    omega
  have t : Loom.cols (input (x,w,k)) = (probes x).1 := rfl
  have b : Loom.intervals (input (x,w,k)) ≤ issue x w k := intervals u.census g
  rw [cost]
  apply le_trans _ (le_add_of_nonneg_left (by unfold scanFee; positivity))
  rw [Loom.totalCost,Loom.height,Loom.amount,mul_left_comm,Nat.cast_add,Nat.cast_one]
  apply mul_le_mul _ _ (by unfold Loom.unit Loom.factor; positivity) (by positivity)
  · change (count x w k:ℝ) + _ + 1 ≤ _
    gcongr
  unfold rate Loom.unit
  rw [t]
  have l := logFactor_mono h
  have r := Loom.factor_mono e p
  have f := zero_le_one.trans (Loom.factor_one e (Loom.steps (input (x,w,k))))
  gcongr

theorem area (e : 0 < δ) :
    ((probes x).1:ℝ)*count x w k ≤ cost δ x r w k := by
  let y := input (x,w,k)
  rw [mul_comm]
  refine (Loom.box e y).2.2.trans (le_trans ?_ (charge u d g e))
  exact le_mul_of_one_le_left (zero_le_one.trans (Loom.amount_one e _))
    (by simp [Loom.height])

end NR15.Flag.Static
