import FastLDMI.Execution.Parity.Cells
import FastLDMI.Audit.Whole.Calls

/-! # Exact halving on the real callback arguments of a public tape -/

namespace FastLDMI.ParityAudit
open LDMI Scaling Scaling.DigitSteps
open Envelope Reduction Reduction.Physical

set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500
set_option maxHeartbeats 300000

variable {A S : Type} {m : ℕ} {p : Routines A S m}

def Covered (l : Whole.Tape p) : Prop :=
  ∀ b, Whole.Event.scaling b ∈ l → Checked b

theorem Covered.append {l j : Whole.Tape p} (a : Covered l) (b : Covered j) :
    Covered (l ++ j) := fun e w => (List.mem_append.mp w).elim (a e) (b e)

theorem covered_shell (p : Routines A S m) (l : List LDMI.Event) : Covered (Whole.shell p l) := by
  intro b w
  obtain ⟨_,_,e⟩ := List.mem_map.mp w
  contradiction

theorem Safe.inner {l : Log p} (h : Safe l) : Covered (Whole.inner l) := by
  intro b w
  obtain ⟨a,t,e⟩ := List.mem_map.mp w
  exact Whole.Event.scaling.inj e ▸ h a t

theorem Covered.join {l : Whole.Tape p} (h : Covered l) (a b : List LDMI.Event) :
    Covered (Whole.join a l b) :=
  ((((covered_shell p a).append (covered_shell p _)).append h).append
    (covered_shell p _)).append (covered_shell p b)

variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ} {J : IntegerInput n x y K}
    {s : LDMI.Result n x y} {P : Global.Program} {test : ZeroOracle z}

theorem outer [DecidableEq K] (v : Backend n x y K) {l : Whole.Tape (calls v)}
    (r : Whole.outer v J s l) : Covered l := by
  obtain ⟨_,_,_,_,_,a,_,_,rfl⟩ := r
  apply Covered.join
  obtain ⟨_,b,rfl⟩ := a
  apply Covered.append
  · exact ((simple (calls v) _).append (simple _ [.pass])).inner
  obtain ⟨_,_,_,_,_,c,_,_,rfl⟩ := b
  apply Covered.join
  obtain ⟨_,d,rfl⟩ := c
  exact ((Issues.seq Issues.atom (Issues.optimizer (calls v))) d).inner

theorem body {l : P.Trace test n x y} (r : P.body test J s l) : Covered l := by
  letI := test.equality
  exact outer (P.pages K n x y) r

theorem journal {l : P.Journal test n x y} (r : P.recorded test J s l) : Covered l.tape := by
  obtain ⟨l,g,rfl⟩ := r
  intro b u
  exact body g b ((List.mem_cons.mp u).resolve_left (by simp))

variable {r : Routines (Numeric.Entry.Code.First.M m K) S m}

/-- The output, cost and run witness refer to the actual first callback. -/
def HasFirst (l : Whole.Tape r) := ∃ a y t, ∃ e : r.first a y t,
  Whole.Event.scaling (.first a y t e) ∈ l ∧ Initial a

theorem Covered.first {l : Whole.Tape r} (v : Covered l) {a y t} {e : r.first a y t}
    (u : Whole.Event.scaling (.first a y t e) ∈ l) : Initial a :=
  Fees.initial (v _ u)

omit [Field K] in
theorem Covered.next {l : Whole.Tape r} (v : Covered l) {a y t} {e : r.next a y t}
    (u : Whole.Event.scaling (.next a y t e) ∈ l) :
    ∃ b : Fin m → ℤ, ∀ j, Slot a.1.2.1 (a.1.2.2 j) (b j) :=
  Fees.slots (v _ u)

theorem Covered.hasFirst {l : Whole.Tape r} (v : Covered l)
    (w : Scaling.DigitSteps.Event.first ∈ Whole.highlights l) : HasFirst l := by
  obtain ⟨u,t,e⟩ := List.mem_filterMap.mp w
  cases u with
  | reduction => contradiction
  | scaling b =>
    cases b with
    | unit op => cases op <;> simp [Whole.pick,DigitSteps.event,DigitSteps.mark] at e
    | first a y k h => exact ⟨a,y,k,h,t,v.first t⟩
    | next => simp [Whole.pick,DigitSteps.event] at e

/-- The first callback is present on each public run. Every callback in
the journal satisfies the decoder guarantee, including all later digits. -/
theorem recorded_fees (h : IsSkew J) {l : P.Journal test n x y} (u : P.recorded test J s l) :
    HasFirst l.tape ∧ Covered l.tape := by
  have v := journal u
  obtain ⟨_,_,e⟩ := Global.Program.recorded_order h u
  refine ⟨v.hasFirst ?_,v⟩
  rw [e]
  exact List.mem_cons_self

end FastLDMI.ParityAudit
