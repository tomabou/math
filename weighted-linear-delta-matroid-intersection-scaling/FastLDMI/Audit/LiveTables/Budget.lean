import FastLDMI.Audit.LiveTables.Core

/-! Recover a joint budget for the two additional Schur outputs from the installed inverse bound. -/

namespace FastLDMI.Audit.LiveTables
open MM MM.Schur Coefficients
open MatrixLoops (loads lookup select)
noncomputable section

variable {s : Seed} {g : Kernels} {ε x y z t C S T B : ℝ}

/-- The two extra multiplications and the quadratic terms refer to the padded side. -/
def joint (B S ε : ℝ) : ℝ := B + (S + S + 1000) * (2:ℝ)^(9/4+ε)

theorem le_joint (a : 0 < S) : B ≤ joint B S ε :=
  le_add_of_nonneg_right (by positivity)

theorem Core.budget_bound (h : Core g ε B C) (e : 0 < ε) (a : 0 < S)
    (w : Rectangular g.wide 1 1 1 (9/4+ε) S) (F : Type) [Field F]
    {z : F → Bool} (test : LDMI.ZeroOracle z) (m n : ℕ) :
    (budget g.wide F m n (depth m n) : ℝ) ≤
      joint B S ε * ((max m n + 1 : ℕ) : ℝ)^(9/4+ε) := by
  let d := depth m n
  let L := width d
  let N := max m n + 1
  let t : ℝ := 9/4+ε
  have ht : 2 ≤ t := by unfold t; linarith
  obtain ⟨hm,hn,hcap⟩ := fits m n
  have hl : 0 < L := width_pos _
  have hh : (1 : ℝ) ≤ L := by exact_mod_cast hl
  have hq : (L : ℝ)^2 ≤ (L : ℝ)^t := by
    simpa using Real.rpow_le_rpow_of_exponent_le hh ht
  have hw : (L : ℝ)^t ≤ (2 : ℝ)^t * (N : ℝ)^t := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ (by linarith)
    exact_mod_cast hcap
  calc
    _ = ((recCost g.wide F d + 27*d : ℕ) : ℝ) +
        (g.wide.work F L m m n : ℝ) + (g.wide.work F L n n m : ℝ) +
        1000*(L : ℝ)^2 := by
      unfold budget
      push_cast
      rfl
    _ ≤ B*(N:ℝ)^t + S*(L:ℝ)^t + S*(L:ℝ)^t + 1000*(L:ℝ)^t :=
      add_le_add (add_le_add (add_le_add (h.recursive_bound w.good F test m n)
        (w.work_bound F hl hm hm hn)) (w.work_bound F hl hn hn hm))
        (mul_le_mul_of_nonneg_left hq (by norm_num))
    _ = B*(N:ℝ)^t + (S+S+1000)*(L:ℝ)^t := by ring
    _ ≤ B*(N:ℝ)^t + (S+S+1000)*((2:ℝ)^t * (N:ℝ)^t) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hw (by positivity))
    _ = _ := by
      change _ = (B + (S+S+1000) * (2:ℝ)^t) * (N:ℝ)^t
      ring

end
end FastLDMI.Audit.LiveTables
