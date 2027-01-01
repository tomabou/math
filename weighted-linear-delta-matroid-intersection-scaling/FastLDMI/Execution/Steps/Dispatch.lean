import FastLDMI.Execution.Steps.Micro
import FastLDMI.Spoke.Tick
import FastLDMI.Blocking.Pipe.Scalar.ProgramTime
import FastLDMI.Maintain.Unit

/-! The same lists of operations account for calls made by the surrounding
languages. The outer call instruction, when present, is a single jump. -/

open LDMI
namespace FastLDMI.Steps
open Scan

variable {A B V I X K : Type} [Field K] [DecidableEq K] {n m : ℕ} {f : A → B}

def Evaluation.call (p : Evaluation A) : Evaluation A := ⟨p.value,.jump :: p.events⟩

theorem Evaluation.Emits.call {p : Evaluation A} {a : A} (h : p.Emits a n) :
    p.call.Emits a (1+n) := by
  refine ⟨h.1,?_⟩
  simp only [Evaluation.call,List.length_cons,h.2,Nat.add_comm]

theorem tick_exact [DecidableEq V] {d : Axis V} (p : Scan.Machine.Code d K n f) (x : A) :
    (runScan p x).call.Emits (Spoke.Tick.run p x).val (Spoke.Tick.run p x).time :=
  (scan_exact p x).call

theorem pulse_exact (p : Micro.Code K n f) (x : A) :
    (runMicro p x).call.Emits (Pulse.eval p x).val (Pulse.eval p x).time :=
  (micro_exact p x).call

open Blocking.Route.Pipe.Memo.Conveyor.Scalar in
theorem invoke_exact (p : Micro.Code K n f) (x : A) :
    (runMicro p x).Emits (invoke p x).value (invoke p x).cost :=
  micro_exact p x

open Blocking.Route.Pipe.Memo.Conveyor.Scalar in
theorem internal_exact [LinearOrder I] [LinearOrder X] [Fintype I] [Fintype X]
    {w : Zone I X K}
    (p : Micro.Code K n f) (h : n ≤ m * w.size) (x : A) :
    (runMicro p x).Emits (f x) ((Program.micro p h).time x) :=
  micro_exact p x

open Arbor
theorem forest_step [DecidableEq V] [Fintype V] {P : Input V K}
    {x : Store V K} {L : Matrix V V K} {t : Finset V} {c : ℤ} (d : Axis V)
    (w : Forest P All x L) (a : Alt P.mat) (z : Active P x t c) :
    let u := runMicro (Arbor.Code.execute d K) (P.mate,x,t)
    Arbor.Code.Correct P x L t d u.value ∧
      u.events.length ≤ 192000 * (Fintype.card V + 1)^2 := by
  let q := Arbor.Code.execute d K
  let j := (P.mate,x,t)
  obtain ⟨v,e⟩ := micro_exact q j
  obtain ⟨⟨y,b⟩,⟨⟨h,r⟩,u,p⟩,_⟩ := Arbor.Code.unit d w a z
  exact ⟨(v.trans h.symm).symm ▸ p,(e.trans r.symm).trans_le u⟩

end FastLDMI.Steps
