import NR15.Digit.Finish

/-! Form the true extended matrix and initial charges of a digit from
the preceding compact carry. Only one tabulation of width p+h is charged. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Digit.Stage
open NR53 NR53.Phase
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}

theorem width_le (h : 0 ≤ σ) (d : ℕ) (z : Stage F) :
    (z.x.pairs:ℝ) ≤ z.bill σ d := by
  have u := Real.one_le_rpow (show (1:ℝ) ≤ z.x.rows by exact_mod_cast z.pos) h
  have v := one_le_pow₀ (show (1:ℝ) ≤ logFactor (z.x.pairs+z.x.rows)
    by exact_mod_cast logFactor_pos _) (n:=d)
  exact (le_mul_of_one_le_left (by positivity) u).trans
    (le_mul_of_one_le_right (by positivity) v)

theorem enough (h : 0 ≤ σ) (d : ℕ) : Budget (fun t : Stage F => t.bill σ d) :=
  fun z => z.budget h d

theorem array_price (h : 0 ≤ σ) (d : ℕ) :
    Paid F (input (F:=F)) (fun i => i.array.2.2) (fun z => z.bill σ d) := by
  let T := fun t : Stage F => ((6:ℕ):ℝ) * t.bill σ d
  have b : Budget T := (enough h d).grow (fun i =>
    le_mul_of_one_le_left ((enough h d).nonneg i) (by norm_num))
  let X := Input F × Carry F
  have x := Fixed.var (F:=F) (X:=X)
  have i := Fixed.var (F:=F) (X:=X × ℕ)
  have n := x.fst.fst.snd.inc x.snd.snd.snd.fst.fst
  have y := Fixed.by_test (i.snd.lt i.fst.fst.fst.snd)
    ((Fixed.num 4).scale (i.fst.fst.snd.snd.get i.snd)) (.int 0)
  apply Paid.grow (T:=T) _ 6 (fun i => le_rfl)
  apply (Fixed.payTab n (.int 0) y input b ?_).congr ?_
  · intro t
    have hp := t.bounds.2.2.2.2.1
    exact (Nat.cast_le.mpr hp).trans (by
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (width_le h d _) (by positivity))
  · intro t
    simp [array,pairs,input,extra,Input.pairs]
    rfl

theorem pay_task (h : 0 ≤ σ) (d : ℕ) :
    Paid F (input (F:=F)) task (fun t => t.bill σ d) := by
  have x := Fixed.var (F:=F) (X:=Input F × Carry F)
  have q := x.snd.snd.snd
  have j := q.fst.fst
  have a := ((x.fst.fst.fst.inc j).inc j).pair (x.fst.fst.snd.inc j)
  have b := enough (F:=F) h d
  exact ((a.paid input b).pair ((q.fst.snd.paid input b).pair (array_price h d))).pair
    (q.snd.paid input b)

theorem task_rate (h : 0 ≤ σ) (d : ℕ) (z : Stage F) :
    rate σ d z.rows z.pairs ≤ scale σ 6 d * z.bill σ d :=
  rate_le d h z.bounds.2.2.1 z.bounds.2.2.2.2.1

theorem task_limit (k : ℕ) (z : Stage F) :
    lag k z.rows z.pairs ≤ (6+1)^k * z.limit k :=
  limit_le k z.bounds.2.2.1 z.bounds.2.2.2.2.1

end NR15.Digit.Stage
