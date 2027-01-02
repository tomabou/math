import NR15.Recursive.Known

/-! Scalar implementation of the auxiliary signed-digit table. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Recursive.Known
open NR53 NR53.Phase Finset Digit
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ} {d : ℕ} (z : Known F)

def per (σ : ℝ) (d : ℕ) := rate σ d z.data.rows z.data.pairs
def all (σ : ℝ) (d : ℕ) := (z.length:ℝ)*z.per σ d
def delay (k : ℕ) := lag k z.data.rows z.data.pairs
def record := (z.table,z.initial)

theorem length_pos : 0 < z.length := Nat.succ_pos _

theorem length_bound : z.length ≤ 6*logFactor (z.data.pairs+z.data.rows)*logFactor (high z.data) := by
  have h := digits_bound z.data.rows 0 (high z.data)
  rw [mul_zero,zero_add] at h
  have a := logFactor_mono (Nat.le_add_left z.data.rows z.data.pairs)
  have b := Nat.mul_le_mul_right (logFactor (high z.data)) a
  have v := Nat.mul_pos (logFactor_pos (z.data.pairs+z.data.rows)) (logFactor_pos (high z.data))
  unfold length
  rw [mul_assoc] at h ⊢
  omega

theorem covers (p : 0 ≤ σ) (d : ℕ) : (z.data.pairs:ℝ) ≤ z.per σ d := by
  have u := Real.one_le_rpow (show (1:ℝ) ≤ z.data.rows by exact_mod_cast z.pos) p
  have v := one_le_pow₀ (show (1:ℝ) ≤ logFactor (z.data.pairs+z.data.rows)
    by exact_mod_cast logFactor_pos _) (n:=d)
  exact (le_mul_of_one_le_left (by positivity) u).trans
    (le_mul_of_one_le_right (by positivity) v)

theorem unit_budget (p : 0 ≤ σ) (d : ℕ) :
    Budget (fun z : Known F => z.per σ d) :=
  (Budget.of_nat positions).grow fun i => i.covers p d

theorem budget (p : 0 ≤ σ) (d : ℕ) : Budget (fun z : Known F => z.all σ d) :=
  (Budget.of_nat length_pos).mul (unit_budget p d)

theorem small (p : 0 ≤ σ) (d : ℕ) : z.per σ d ≤ z.all σ d :=
  le_mul_of_one_le_left ((unit_budget p d).nonneg z) ((Budget.of_nat length_pos) z)

theorem pay_length (p : 0 ≤ σ) :
    Paid F (input (F:=F)) length (fun z => z.all σ d) := by
  have b := budget (F:=F) p d
  have x := Paid.input (F:=F) (a:=input (F:=F)) (T:=fun z => z.all σ d)
  have y := x.fst.seq (paid_high data b (fun i => (i.covers p d).trans (i.small p d)))
  have u := paid_digits F (fun i : Known F => i.data.rows) (fun i => high i.data)
  have j := (x.fst.fst.fst.pair y).seq (u.mono (U:=fun z : Known F => z.all σ d) (by
    intro i
    exact (Nat.cast_le.mpr (Nat.le_succ _)).trans (le_mul_of_one_le_right
      (by positivity) (unit_budget p d i))))
  exact j.thenFixed (Fixed.var.inc (.num 1)) b

theorem pay_scaled (p : 0 ≤ σ) :
    Paid F (input (F:=F)) scaledInput (fun z => z.all σ d) := by
  have b := budget (F:=F) p d
  have x := Paid.input (F:=F) (a:=input (F:=F)) (T:=fun z => z.all σ d)
  have a := Fixed.var (F:=F) (X:=Input F)
  have j := Fixed.var (F:=F) (X:=Input F × ℕ)
  have y := (j.fst.fst.fst.inc (.num 1)).scale (j.fst.snd.snd.get j.snd)
  have t := Fixed.payTab a.fst.snd (.int 0) y data b
    (fun i => (i.covers p d).trans (i.small p d))
  apply x.fst.fst.pair
  apply x.fst.snd.fst.pair
  exact (x.fst.seq t).congr (by intro i; simp [Input.pairs,Input.rows])

theorem pay_table (p : 0 ≤ σ) :
    Paid F (input (F:=F)) table (fun z => z.all σ d) := by
  have x := pay_scaled (F:=F) (d:=d) p
  have h := pay_length (F:=F) (d:=d) p
  have t := paid_truncated F (fun z : Known F => z.data.pairs)
    length (fun z => z.scaledInput.2.2) positions length_pos
  refine (x.pair h).pair (((x.fst.snd.pair x.snd.snd).pair h).seq (t.mono ?_))
  exact fun i => mul_le_mul_of_nonneg_left (i.covers p d) (by positivity)

theorem pay_record (p : 0 ≤ σ) :
    Paid F (input (F:=F)) record (fun z => z.all σ d) := by
  have x := Fixed.var (F:=F) (X:=Input F × Mem Bool)
  have tree := (Fixed.num (F:=F) (X:=Input F × Mem Bool) 0).pair
    ((Fixed.int (-4)).empty.pair ((Fixed.bit false).empty.empty.pair (Fixed.num 0).empty))
  have a := x.snd.pair ((Fixed.bit false).empty.pair
    (((Fixed.num 0).pair x.fst.snd.fst).pair tree))
  exact (pay_table p).pair (a.paid input (budget p d))

end NR15.Recursive.Known
