import NR15.Flake.Spend

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flake


open NR53 NR15.Handoff
open NR53.Front (Cabinet)
open NR15.Chain (Answer test start unit size Send Join bottom fixed_unit fixed_test
  fixed_bottom blank pay_send pay_join Query Desk startAt Strip args after mask report dark axes
  fixed_report fixed_dark fixed_axes)
variable {F : Type} [Field F] [DecidableEq F] {δ c₀ c₁ c₂ T : ℝ}
  {x x' : Chain.Task F} {y y' y₁ y₂ : Answer F} {z z' w w' : Cabinet F}

open NR15.Frost (Snapshot Posted)

variable {a a' b b' : Desk F} {k : ℕ} {u : Chain.Strip}

variable {j₀ j₁ : Mem ℕ} {n : ℕ}
def Entry (δ : ℝ) : Run.Row (Query F) (Desk F × Mem ℕ) :=
  fun u z t => ∃ y v₀ v₁ v₂, Spend δ u z.1 y v₀ v₁ v₂ t ∧ z.2 = y.1.2

theorem pay_entry (d₀ : 0 < δ) : Run.Bill F (Entry (F:=F) δ) := by
  apply Run.Bill.uniform
  intro I a b t e
  choose y v₀ v₁ v₂ w g using e
  have h : NR53.Budget t := fun i => (w i).pos
  have x := Paid.input (F:=F) (a:=a) (T:=t)
  have r : Paid F a (fun i => startAt (a i)) t :=
    x.fst.pair (x.snd.fst.pair (x.snd.snd.fst.fst.pair x.snd.snd.snd))
  have z := r.seq (((pay_result d₀).paid (fun i => (w i).runs)).mono (fun i => (w i).pay.1))
  have s := (r.pair z).seq (fixed_report.paid _ h)
  have f : Fixed F (fun u : Chain.Task F => mask u (start u)) := by unfold mask start; circuit
  have k := r.seq (f.paid _ h)
  have m := r.seq (fixed_dark.paid _ h)
  have n := r.seq (fixed_axes.paid _ h)
  have j : Paid F a (fun i => args (a i) (y i)) t := (s.pair (m.pair k)).pair x.snd.snd.fst
  have l := j.seq ((pay_modify d₀ _ (fun i => (w i).both)).mono (fun i => (w i).pay.2.1))
  have y' := ((s.pair (n.pair x.fst.fst.fst.snd)).pair x.snd.snd.snd).seq
    (pay_use d₀ _ h (fun i => (w i).trial.mono (w i).pay.2.2))
  exact ((z.fst.fst.pair (l.pair y')).pair z.fst.snd).congr
    (fun i => Prod.ext (w i).out.symm (g i).symm)





end NR15.Flake
