import NR15.Recursive.Scale
import NR15.Recursive.Table

/-! The uniform recursive basis computation, including the ordering of
the signed digits and the final certificate. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Recursive.Known
open NR53 NR53.Phase Digit
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ} (s : Passes F σ)

theorem pay_step (p : 0 ≤ σ) :
    Paced F (fun j : Tick (length (F:=F)) => ((j.1.record,j.2.val),j.1.current s j.2.val))
      (fun j => j.1.current s (j.2.val+1)) (fun j => j.1.per σ s.degree)
      (fun j => j.1.delay s.delay) := by
  have b := (unit_budget (F:=F) p s.degree).pull (fun j : Tick (length (F:=F)) => j.1)
  have a := Paid.input (F:=F)
    (a:=fun j : Tick (length (F:=F)) => ((j.1.record,j.2.val),j.1.current s j.2.val))
    (T:=fun j => j.1.per σ s.degree)
  have next := a.fst.snd.thenFixed (Fixed.var.inc (.num 1)) b
  have y := (a.fst.fst.fst.pair next).thenFixed fixed_view b
  have e := y.congr (f:=fun j => j.1.atFrame (j.2.val+1))
    (fun j => (j.1.next_frame j.2.val).symm)
  exact ((e.pair a.snd).paced _).seq ((s.cost.pull (step s)).congr
    (fun j => (advance s j).symm))

theorem pay_result (p : 0 ≤ σ) :
    Paced F (input (F:=F)) (fun z => z.result s)
      (fun z => z.all σ s.degree) (fun z => z.delay s.delay) := by
  have b := budget (F:=F) p s.degree
  have a := Paid.input (F:=F) (a:=record (F:=F)) (T:=fun z => z.all σ s.degree)
  apply ((pay_record p).paced _).seq
  refine Paced.amortized (s:=fun z k => z.current s k)
    (U:=fun z _ => z.per σ s.degree) (n:=length) b
    (fun i _ _ => unit_budget p _ i) 1 ?_ (a.fst.fst.snd.paced _)
    ((a.snd.congr (fun z => (z.first s).symm)).paced _) (pay_step s p)
  intro i
  simp [all]

theorem pay_result_log (p : 0 ≤ σ) :
    Paced F (input (F:=F)) (fun z => z.result s)
      (fun z => rate σ (s.degree+1) z.data.rows z.data.pairs * logFactor (high z.data))
      (fun z => z.delay s.delay) := by
  apply (pay_result s p).grow 6
  intro i
  have a : (i.length:ℝ) ≤ 6 * (logFactor (i.data.pairs+i.data.rows):ℝ) *
      logFactor (high i.data) := by exact_mod_cast i.length_bound
  unfold all per rate
  refine (mul_le_mul_of_nonneg_right a (by positivity)).trans_eq ?_
  rw [pow_succ]
  push_cast
  ring

end NR15.Recursive.Known
