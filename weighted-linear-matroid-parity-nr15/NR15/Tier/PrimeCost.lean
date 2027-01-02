import NR15.Tier.PrimeRate
/-! No calls to an ordinary cardinality solver are made here.
Only normalization, scans and the fixed-basis chart are paid. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Digit.Prime
open NR53 NR53.Phys NR53.Skew NR53.Front NR53.Wedge NR53.Branched
open NR53.Phase NR53.Ordinary NR53.Packing Finset Matrix
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {r p n h : ℕ}
  {J : Selection p} {S : Selection r} {A B : Mat F r p}
  {L : Prices r h} {c : Fin p → ℤ}

variable {σ : ℝ} (s : 5/4 < σ)
include s

theorem pay_axial :
    Paid F (data (F:=F)) axial (fee σ) :=
  (Legs.paid_entry _).mono fun t => (covers (by linarith : 1 ≤ σ) t).1

theorem pay_labels :
    Paid F (data (F:=F)) (fun t => labels (data t)) (fee σ) := by
  have a : 1 ≤ σ := by linarith
  have b := budget (F:=F) a
  have p := Legs.paid_leaders (data (F:=F)) b (by
    intro t
    change (t.pairs:ℝ)*((t.rows:ℝ)+1) ≤ _
    rw [mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α:=ℝ) t.pairs] :
      (t.pairs:ℝ) ≤ 2*t.pairs+1) (by positivity)) (covers a t).1)
  have e : Fixed F (fun v : (Legs.Data F × Mem ℕ) × ℕ => pair v.1.1 v.1.2 v.2) := by circuit
  exact (Paid.input.pair p).seq (Fixed.payTab Fixed.var.fst.fst.fst.snd
    (show Fixed F (fun _ : Legs.Data F × Mem ℕ => ((0,0,0,0):Chart.Cell F)) by circuit)
    e (fun t => (data t,Legs.leaders (data t))) b (fun t => (count_le a t).2))

theorem pay_origin :
    Paid F (data (F:=F)) origin (fee σ) := by
  have b := budget (F:=F) (show 1 ≤ σ by linarith)
  have x := Paid.input (F:=F) (a:=data (F:=F)) (T:=fee σ)
  have z := ((Fixed.bit (F:=F) false).empty.pair (Fixed.bit true).empty).paid (data (F:=F)) b
  exact (x.fst.fst.pair ((pay_axial s).fst.pair x.fst.snd.snd)).pair z

def dict (t : Stage F) := post (origin t) (axial t).2.1 (axial t).2.2

theorem pay_surface :
    Paid F (data (F:=F)) surface (fee σ) := by
  have a : 1 ≤ σ := by linarith
  have v (t : Stage F) : Valid (origin t) := units_valid _
  have q : Paid F (data (F:=F)) dict (fee σ) :=
    ((pay_origin s).pair (pay_axial s).snd).seq
      ((paid_post (u:=fun t => (axial t).2.1) (v:=fun t => (axial t).2.2)
        (dense s) v).mono (fun t => (covers a t).2.1))
  have p := (pay_origin s).seq (paid_pairTips _ v (budget a)
      (fun t => (count_le a t).1) (fun t => (count_le a t).2))
  exact (q.pair p).seq (paid_load _ (budget a) (fun t =>
    (Nat.cast_le.mpr (size t).2).trans (covers a t).2.2))

theorem pay_panel :
    Paid F (Stage.task (F:=F)) (fun t => Tier.Study.panel (frame t)) (fee σ) := by
  have b := budget (F:=F) (show 1 ≤ σ by linarith)
  have r := Paid.input (F:=F) (a:=Stage.task (F:=F)) (T:=fee σ)
  have z := r.fst.pair r.snd.snd.fst
  exact ((z.seq (pay_origin s)).snd.pair (r.snd.snd.pair (z.seq (pay_surface s)))).pair
    (((Fixed.bit false).empty.paid _ b).pair (z.seq (pay_labels s)))

theorem paid (d : ℕ) :
    Paid F (Stage.input (F:=F)) (fun t => Tier.Study.panel (frame t))
      (fun t => t.bill σ d) :=
  (Stage.pay_task (by linarith) d).seq ((pay_panel s).grow _ (allowance (by linarith) d))

end NR15.Digit.Prime
