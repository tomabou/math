import NR15.Wake.Entry
import NR15.Flake.Rebuild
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

open NR15.Run NR15.Ascent
abbrev Context (F : Type) := Cursor F × ℕ × Mem ℕ

def noting (δ : ℝ) : Row (Context F) (Context F) := fun q r t =>
  resume q.1 ∧ r.1.1 = (q.1.1.1,q.1.1.2-1) ∧ r.2.1 = q.2.1 ∧
  ∃ c u, Entry δ (q.1.1.1 (q.1.1.2-1),q.1.2) (r.1.2,u) c ∧
    r.2.2 = Journal.meet q.2.1 q.2.2 u ∧ t = c + q.2.1

theorem noted {q r : Context F} (e : noting δ q r c₀) :
    resume q.1 = true ∧ 1 ≤ c₀ := by
  obtain ⟨p,_,_,c,u,⟨_,_,_,_,w,_⟩,_,rfl⟩ := e
  exact ⟨p,le_add_of_le_of_nonneg w.pos (by positivity)⟩

theorem pay_noting (h : 0 < δ) : Bill F (noting (F:=F) δ) := by
  apply Bill.uniform
  intro I a b t w
  have v : Budget t := fun i => (noted (w i)).2
  choose c u a₀ a₁ a₂ using (fun i => (w i).2.2.2)
  have d : Budget c := by
    intro i
    obtain ⟨_,_,_,_,e,_⟩ := a₀ i
    exact e.pos
  have e : Fixed F (fun q : Context F => (q.1.1.1,q.1.1.2-1)) := by circuit
  have r : Fixed F (fun q : Context F => (q.1.1.1 (q.1.1.2-1),q.1.2)) := by circuit
  have y : Paid F a (fun i => ((b i).1.2,u i)) t := ((r.paid a d).seq ((pay_entry h).paid a₀)).mono
    (fun i => (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans_eq (a₂ i).symm)
  have p := Paid.input (F:=F) (a:=a) (T:=t)
  have m := (p.snd.fst.pair (p.snd.snd.pair y.snd)).seq
    (Journal.pay_meet _ v (fun i => show ((a i).2.1:ℝ) ≤ t i from
      (le_add_of_nonneg_left (zero_le_one.trans (d i))).trans_eq (a₂ i).symm))
  exact (((e.paid a v).pair y.fst).pair (p.snd.fst.pair m)).congr
    (fun i => Prod.ext (Prod.ext (w i).2.1.symm rfl) (Prod.ext (w i).2.2.1.symm (a₁ i).symm))

def noted_run (δ : ℝ) : Row (Context F) (Desk F × Mem ℕ) := fun q r t =>
  Stopped (noting δ) (fun v => resume v.1) (q,q.1.1.2) (((q.1.1.1,0),r.1),q.2.1,r.2) t

theorem pay_noted_run (h : 0 < δ) : Bill F (noted_run (F:=F) δ) := by
  have v := (pay_noting (F:=F) h).stop (test:=fun v => resume v.1)
    (by unfold resume;circuit) noted
  apply Bill.uniform
  intro I a b t w
  have y := (Paid.input.pair Paid.input.fst.fst.snd).seq (v.paid (fun i => w i))
  exact y.fst.snd.pair y.snd.snd


end NR15.Flake
