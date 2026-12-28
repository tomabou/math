import GMP.Strict.Traversal

/-!
# Absorbing the actual arithmetic surcharge

A raw pass reads each pair in 18 operations. Constructing the two
operands locally adds six, so all input-dependent work in that
change costs at most one third of the old trace. The computation
of the pair count and initialization of the other literals have
fixed costs. The guards and the checked sparse library are applied
after this estimate.
-/

namespace GMP.Execution.Strict

open List Locality

private theorem contains (a : Array ℕ) (i : ℕ) :
    (Screen.labels.eval (a,i)).2 <+ block := by
  rw [First.block]
  decide

theorem contains_pass (a : Array ℕ) (m : ℕ) :
    First.pass a m <+ blocks m ∧ (First.pass a m).length = 18*m := by
  induction m with
  | zero => exact ⟨.refl _,rfl⟩
  | succ m ih =>
    refine ⟨(contains a m).append ih.1,?_⟩
    rw [First.pass,List.length_append,First.block,ih.2]
    change 18 + 18*m = _
    omega

theorem prior_length (p : GraphicCode) {n m : ℕ} {a : Array ℕ}
    (valid : Endpoints.Valid n m a) :
    18*m ≤ ((Screen.compile p).eval (n,a)).2.length := by
  have h := (First.compiled p (n,a)).length_le
  rw [← (contains_pass a m).2]
  simpa only [valid.1,Nat.mul_div_cancel_left m (by decide : 0 < 4)] using h

noncomputable def rate (A : ℕ) (C : ℝ) : ℝ := 5*(4*C/3 + (A:ℝ) + 4)

theorem charge {m A old fresh t : ℕ} {C R : ℝ}
    (unit : 1 ≤ R) (price : (old : ℝ) ≤ C*R)
    (pass : 18*m ≤ old) (cost : fresh = old+A+4+6*m) (guards : t ≤ 5*fresh) :
    (t : ℝ) ≤ rate A C * R := by
  have nat : 3*t ≤ 20*old+15*(A+4) := by omega
  have real : 3*(t : ℝ) ≤ 20*(old : ℝ)+15*((A:ℝ)+4) := by exact_mod_cast nat
  have paid := mul_le_mul_of_nonneg_left unit (Nat.cast_nonneg (α := ℝ) A)
  unfold rate
  linarith only [real,price,unit,paid]

theorem allowance_one (n m : ℕ) : 1 ≤ allowance n m := by
  by_cases zero : n = 0
  · simp [allowance,zero]
  have hn := Nat.pos_of_ne_zero zero
  rw [allowance_pos hn]
  exact le_trans (by exact_mod_cast hn) (Time.target_ge_vertices hn m)

end GMP.Execution.Strict
