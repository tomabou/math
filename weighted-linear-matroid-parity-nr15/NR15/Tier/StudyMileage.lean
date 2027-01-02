import NR15.Tier.StudyMeter
/-! The number of signed transitions is logarithmic in the real
rank, regardless of the prior certificate and the numeric weights. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study.Record
open NR53 NR53.Phase NR15.Digit Finset
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ} {s : Passes F σ}
  (u : Record s) (j : SignedTerminal.Job F)

def seed (j : SignedTerminal.Job F) := (base j,j.d)
def toCycle (z : Tick (count (F:=F))) : Cycle F :=
  ⟨z.1,⟨z.2.val,lt_of_lt_of_le z.2.isLt (Nat.sub_le ..)⟩⟩
def last (j : SignedTerminal.Job F) : Cycle F :=
  ⟨j,⟨count j,by change j.t.length - 1 < j.t.length;have := j.t.length_pos;omega⟩⟩
abbrev final (j : SignedTerminal.Job F) := u.packet j (count j)

variable (h : 3/2 ≤ σ)
include h

theorem pay_state :
    Paced F (seed (F:=F)) (fun z => u.state z (count z)) u.total (fun z => stop z s) := by
  have p : 0 ≤ σ := by linarith
  have b : Budget u.total := fun z => Shift.Task.budget p _ z.t
  have a := Paid.input (F:=F) (a:=seed (F:=F)) (T:=u.total)
  refine Paced.amortized (s:=u.state) (U:=fun z _ => u.amount z) (n:=count)
    b (fun i _ _ => Shift.Task.unit_budget p _ i.t) 1 ?_ ?_ ?_ ?_
  · intro i
    simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_one,one_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le ..))
      (Shift.Task.unit_budget p _ |>.nonneg i.t)
  · exact ((a.fst.fst.thenFixed (show Fixed F (fun n : ℕ => n - 1) by circuit) b).paced _)
  · exact ((a.fst.snd.snd.pair a.snd).congr (f:=fun z => u.state z 0)
      (fun z => Prod.ext (z.t.first s).symm rfl)).paced _
  let g := fun z : Tick (count (F:=F)) => ((seed z.1,z.2.val),u.state z.1 z.2.val)
  have l := Paid.input (F:=F) (a:=g) (T:=fun z => u.amount z.1)
  exact (((l.fst.fst.fst.pair l.fst.snd).pair l.snd).paced _).seq
    ((u.pay_step h).pull toCycle)

theorem pay_final_total :
    Paced F (SignedTerminal.Job.input (F:=F)) u.final u.total (fun z => stop z s) := by
  have p : 0 ≤ σ := by linarith
  have b : Budget u.total := fun z => Shift.Task.budget p _ z.t
  have m := Paid.input (F:=F) (a:=SignedTerminal.Job.input (F:=F)) (T:=u.total)
  have v : Paid F (SignedTerminal.Job.input (F:=F)) seed u.total :=
    (m.fst.seq ((Shift.Task.pay_record p).pull (fun z : SignedTerminal.Job F => z.t))).pair m.snd
  have i := Paid.input (F:=F) (a:=seed (F:=F)) (T:=u.total)
  have k := i.fst.fst.thenFixed (show Fixed F (fun n : ℕ => n - 1) by circuit) b
  have r := (u.pay_packet h).pull last
  exact (v.paced _).seq ((((i.fst.pair k).paced _).pair (u.pay_state h)).seq
    (r.mono (fun j => j.t.small p _)))

theorem pay_final :
    Paced F (SignedTerminal.Job.input (F:=F)) u.final
      (fun z => z.t.per σ (u.level+1)) (fun z => stop z s) := by
  apply (u.pay_final_total h).grow 3
  intro i
  have a : (i.t.length:ℝ) ≤ 3 * (logFactor (i.t.x.pairs+i.t.x.rows):ℝ) := by
    exact_mod_cast i.t.length_bound
  unfold total Shift.Task.all Shift.Task.per rate
  refine (mul_le_mul_of_nonneg_right a (by positivity)).trans_eq ?_
  rw [pow_succ]
  push_cast
  ring

end NR15.Tier.Study.Record
