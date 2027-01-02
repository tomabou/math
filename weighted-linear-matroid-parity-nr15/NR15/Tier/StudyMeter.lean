import NR15.Tier.StudyCycle
import NR15.Tier.StudyTraffic
import NR15.Tier.ShiftRun

/-! Untagged ordinary state, the real test column and the final
physical panel are computed together with the original delay. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study.Record
open NR53 NR53.Phase NR15.Digit Finset
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ} {s : Passes F σ}
  (u : Record s) (j : SignedTerminal.Job F)

def count (j : SignedTerminal.Job F) := j.t.length - 1
def base (j : SignedTerminal.Job F) := j.t.record
def state (k : ℕ) := (j.t.state s k,u.a j k)
def packet (k : ℕ) := ((stage s j k).input,panel (u.sheet j k),u.a j k)

abbrev level := s.degree + u.degree + 2
abbrev amount := j.t.per σ u.level
abbrev total := j.t.all σ u.level
def stop (j : SignedTerminal.Job F) (s : Passes F σ) := j.t.delay s.delay

abbrev Cycle (F : Type) [Field F] [DecidableEq F] :=
  Tick (fun j : SignedTerminal.Job F => j.t.length)
def initial (z : Cycle F) := ((base z.1,z.2.val),u.state z.1 z.2.val)
abbrev tick (z : Cycle F) : Shift.Task.domain (F:=F) := ⟨z.1.t,z.2⟩
abbrev live (s : Passes F σ) (z : Cycle F) := stage s z.1 z.2.val

variable (h : 3/2 ≤ σ)
include h

omit h in
theorem eq_bill (s : Passes F σ) (z : Cycle F) (d : ℕ) :
    (live s z).bill σ d = z.1.t.per σ d := by
  exact congrArg₂ (Digit.rate σ d) (show (live s z).x.rows = z.1.t.x.rows from rfl)
    (show (live s z).x.pairs = z.1.t.x.pairs from rfl)

omit h in
theorem eq_limit (s : Passes F σ) (z : Cycle F) :
    (live s z).limit s.delay = stop z.1 s := by
  exact congrArg₂ (Digit.lag s.delay) (show (live s z).x.rows = z.1.t.x.rows from rfl)
    (show (live s z).x.pairs = z.1.t.x.pairs from rfl)

omit h in
theorem task_mono (x : Shift.Task F) {d e : ℕ} (w : d ≤ e) :
    x.per σ d ≤ x.per σ e :=
  rate_mono (σ:=σ) (τ:=σ) (p:=x.x.pairs) x.pos le_rfl w

theorem pay_live :
    Paced F u.initial (fun z => (live s z).input)
      (fun z => u.amount z.1) (fun z => stop z.1 s) := by
  have a := Paid.input (F:=F) (a:=u.initial) (T:=fun z => u.amount z.1)
  have m := (Shift.Task.pay_next s (by linarith)).mono
    (U:=fun z => z.1.per σ u.level)
    (fun z => task_mono (σ:=σ) z.1 (show s.degree ≤ u.level by unfold level;omega))
  have y := m.pull (fun z : Cycle F => (⟨z.1.t,z.2⟩ : Shift.Task.domain))
  exact ((((a.fst.fst.snd.fst.pair a.snd.fst.fst).pair a.fst.snd).seq y).pair
    a.snd.fst.snd).paced _

omit h in
theorem stage_mono (t : Stage F) {d e : ℕ} (w : d ≤ e) :
    t.bill σ d ≤ t.bill σ e :=
  rate_mono (σ:=σ) (τ:=σ) (p:=t.x.pairs) t.pos le_rfl w

omit h in
theorem via_stage {Y : Type} {v : Stage F → Y} {d : ℕ}
    (g : Paced F Stage.input v (fun t => t.bill σ d) (fun t => t.limit s.delay))
    (a : d ≤ u.level) :
    Paced F (fun z => (live s z).input) (fun z => v (live s z))
      (fun z => z.1.t.per σ u.level) (fun z => stop z.1 s) := by
  have p := (g.mono (U:=fun t => t.bill σ u.level)
    (fun t => stage_mono (σ:=σ) t a)).pull (live s)
  rw [← funext (fun z => eq_bill s z u.level),← funext (eq_limit s)]
  exact p

theorem pay_packet :
    Paced F u.initial (fun z => u.packet z.1 z.2.val)
      (fun z => u.amount z.1) (fun z => stop z.1 s) := by
  have a := u.pay_live h
  have b := u.via_stage u.paid (by unfold level;omega)
  exact a.pair ((a.seq b).pair Paced.input.snd.snd)

theorem pay_step :
    Paced F u.initial (fun z => u.state z.1 (z.2.val+1))
      (fun z => u.amount z.1) (fun z => stop z.1 s) := by
  have p := u.pay_packet h
  have y := u.via_stage s.cost (by unfold level;omega)
  have w := pay_column h (live s) (fun z => u.sheet z.1 z.2.val)
    (fun z => u.a z.1 z.2.val) (fun z => ⟨u.completed _ (strict z.1 s z.2.val),u.small _⟩)
    (show 2 ≤ u.level by unfold level;omega)
  rw [funext (fun z => eq_bill s z u.level)] at w
  exact (p.fst.fst.pair ((p.fst.seq y).congr
    (fun z => (Shift.Task.advance s (tick z)).symm))).pair
    ((p.seq (w.paced _)).congr (fun z => show Study.next _ = u.a _ (_+1) by rw [a]))

end NR15.Tier.Study.Record
