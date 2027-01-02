import NR15.Tier.ShiftPay
import NR15.Tier.ShiftOrder

/-! Time to obtain a final marked optimum from the old compact
certificate. The exponent of the rank is unchanged. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Shift.Task
open NR53 NR53.Phase NR15.Digit Finset
variable {F : Type} [Field F] [DecidableEq F] (t : Task F)

def successor (first prev : Input F) (k : ℕ) : Input F :=
  (prev.1,prev.2.1,tab 0 prev.pairs (fun i =>
    if k = 0 then first.2.2 i else prev.2.2 i + prev.2.2 i))

theorem next_frame (k : ℕ) :
    successor (t.frame 1) (t.frame k) k = t.frame (k+1) := by
  unfold successor
  cases k with
  | zero =>
    simp [frame,Input.pairs]
    funext i
    by_cases hi : i < t.x.1.2
    · rw [tab_in _ _ hi]
    · rw [tab_out _ _ (not_lt.mp hi),tab_out _ _ (not_lt.mp hi)]
  | succ j =>
    simp only [frame,Input.pairs,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel]
    congr 2
    funext i
    by_cases hi : i < t.x.1.2
    · rw [tab_in _ _ hi,tab_in _ _ hi,tab_in _ _ hi,pow_succ]
      push_cast
      ring
    · rw [tab_out _ _ (not_lt.mp hi),tab_out _ _ (not_lt.mp hi)]

variable {σ : ℝ} (s : Passes F σ)

abbrev domain := Tick (length (F:=F))
def small_frame (j : domain (F:=F)) := ((j.1.frame 1,j.1.frame j.2.val),j.2.val)

theorem pay_next (p : 0 ≤ σ) :
    Paid F (small_frame (F:=F)) (fun j => j.1.frame (j.2.val+1))
      (fun j => j.1.per σ s.degree) := by
  have b := (unit_budget (F:=F) p s.degree).pull (fun j : domain (F:=F) => j.1)
  have x := Fixed.var (F:=F) (X:=(Input F × Input F) × ℕ)
  have a := x.fst.snd.paid small_frame b
  have z : Fixed F (fun y : ((Input F × Input F) × ℕ) × ℕ =>
      if y.1.2 = 0 then y.1.1.1.2.2 y.2 else
        y.1.1.2.2.2 y.2 + y.1.1.2.2.2 y.2) := by circuit
  have y := Fixed.payTab x.fst.snd.fst.snd (.int 0) z small_frame b
    (fun j => j.1.covers p s.degree)
  exact (a.fst.pair (a.snd.fst.pair y)).congr (fun j => j.1.next_frame j.2.val)

theorem pay_step (p : 0 ≤ σ) :
    Paced F (fun j : domain (F:=F) => ((j.1.record,j.2.val),j.1.state s j.2.val))
      (fun j => j.1.state s (j.2.val+1)) (fun j => j.1.per σ s.degree)
      (fun j => j.1.delay s.delay) := by
  have a := Paid.input (F:=F)
    (a:=fun j : domain (F:=F) => ((j.1.record,j.2.val),j.1.state s j.2.val))
    (T:=fun j => j.1.per σ s.degree)
  have e := ((a.fst.fst.snd.fst.pair a.snd.fst).pair a.fst.snd).seq (pay_next s p)
  exact (e.paced _).pair (((e.pair a.snd.snd).paced _).seq ((s.cost.pull (step s)).congr
    (fun j => (advance s j).symm)))

theorem pay_result (p : 0 ≤ σ) :
    Paced F (input (F:=F)) (fun z => z.result s)
      (fun z => z.all σ s.degree) (fun z => z.delay s.delay) := by
  have b := budget (F:=F) p s.degree
  have a := Paid.input (F:=F) (a:=record (F:=F)) (T:=fun z => z.all σ s.degree)
  apply ((pay_record p).paced _).seq
  refine Paced.amortized (s:=fun z k => z.state s k)
    (U:=fun z _ => z.per σ s.degree) (n:=length) b
    (fun i _ _ => unit_budget p _ i) 1 ?_ (a.fst.paced _)
    ((a.snd.snd.congr (fun z => (z.first s).symm)).paced _) (pay_step s p)
  intro i
  simp [all]

theorem pay_result_log (p : 0 ≤ σ) :
    Paced F (input (F:=F)) (fun z => z.result s)
      (fun z => rate σ (s.degree+1) z.x.rows z.x.pairs)
      (fun z => z.delay s.delay) := by
  apply (pay_result s p).grow 3
  intro i
  have a : (i.length:ℝ) ≤ 3 * (logFactor (i.x.pairs+i.x.rows):ℝ) := by
    exact_mod_cast i.length_bound
  unfold all per rate
  refine (mul_le_mul_of_nonneg_right a (by positivity)).trans_eq ?_
  rw [pow_succ]
  push_cast
  ring

end NR15.Tier.Shift.Task
