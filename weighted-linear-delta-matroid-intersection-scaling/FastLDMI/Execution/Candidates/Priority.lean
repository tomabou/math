import FastLDMI.Execution.Candidates.Counter
import FastLDMI.Prefer.History

/-! # One preferred candidate and a constant-size prefix -/

open LDMI
namespace FastLDMI.Candidates
open MM (Result)
noncomputable section

variable {A K : Type} {n k : ℕ}
set_option synthInstance.maxSize 2100
set_option maxRecDepth 3200
set_option maxHeartbeats 260000

open Pulse

/-- Only one list cell is supplied. No list of the n ordinary
candidates is built. Process the priority entry after the regular scan
so it takes precedence whenever its price is minimal. -/
def priority (z : K → Bool) (pos : 0 < n) (q : Fin n → ℤ) (x : Fin n → K)
    (pre : List (Fin n)) : Trace n :=
  let r := scan z pos q x
  match pre with
  | [] => ⟨r.selected,r.events ++ [.tag]⟩
  | i :: _ =>
    let t := step z q x i r.selected
    ⟨t.selected,r.events ++ [.tag,.first] ++ t.events⟩

def preferred (z : K → Bool) (pos : 0 < n) (u : Fin k → Fin n) (i : Fin k)
    (q : Fin n → ℤ) (x : Fin n → K) := do
  let j ← read u i
  let p ← Pulse.cons j []
  invoke (priority z pos q x p).result

theorem pulse_eq {p q : Pulse A} (h : p.val = q.val) (d : p.time = q.time) : p = q := by
  cases p
  cases q
  cases h
  cases d
  rfl

variable [Field K] [DecidableEq K] {z : K → Bool}

theorem priority_eq (h : ZeroOracle z) (pos : 0 < n) (q : Fin n → ℤ) (x : Fin n → K)
    (j : Fin n) :
    (priority z pos q x [j]).result = Adapt.pick pos q x (j :: List.finRange n) := by
  have e := scan_eq h pos q x
  rw [Adapt.pick, ← e]
  simp only [Trace.result,priority,MM.Result.mk.injEq,List.length_append,List.length_cons,
    List.length_nil,step_count,step_value h]
  exact ⟨trivial,by omega⟩

theorem preferred_eq (h : ZeroOracle z) (pos : 0 < n) (u : Fin k → Fin n) (i : Fin k)
    (q : Fin n → ℤ) (x : Fin n → K) :
    preferred z pos u i q x = Prefer.choose pos u i q x := by
  apply pulse_eq <;> simp only [preferred,Prefer.choose,bind_time,bind_val,
    Pulse.cons,Pulse.read,priority_eq h]

theorem preferred_exact (h : ZeroOracle z) (pos : 0 < n) (u : Fin k → Fin n) (i : Fin k)
    (q : Fin n → ℤ) {x : Fin n → K} (nz : x ≠ 0) :
    let r := preferred z pos u i q x
    Polar.Pivots q x r.val ∧ (Polar.Pivots q x (u i) → r.val = u i) ∧
      r.time = 32 + 19*n := by
  rw [preferred_eq h]
  obtain ⟨a,b,_⟩ := Prefer.choose_spec pos u i q nz
  refine ⟨a,b,?_⟩
  simp only [Prefer.choose,bind_time,Pulse.read,Pulse.cons,
    invoke_time,Adapt.pick_cost,List.length_cons,List.length_finRange]
  omega

end
end FastLDMI.Candidates
