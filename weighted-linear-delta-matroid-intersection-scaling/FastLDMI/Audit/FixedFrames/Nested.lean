import FastLDMI.Audit.FixedFrames.Driver
import FastLDMI.Audit.FixedFrames.Metadata
import FastLDMI.Audit.FixedFrames.Loop

/-! Inline every region driver on the trace, including every short layer
taken by recursive invocations. Replace the metadata leaf by its resident
row accesses and retain both task interfaces on every input. -/

set_option linter.unusedSectionVars false
set_option maxRecDepth 3500
set_option maxHeartbeats 500000

namespace FastLDMI.FixedFrames
open LDMI Blocking MM
noncomputable section

variable {T I K : Type} [DecidableEq T] [DecidableEq I]
    [Fintype T] [Fintype I] [Field K] [DecidableEq K]

abbrev Lower (T I K : Type) [DecidableEq T] [DecidableEq I]
    [Fintype T] [Fintype I] [Field K] [DecidableEq K] :=
  ShellCode.Step T I (HI.Code.Bank I) K

abbrev Instruction (T I K : Type) [DecidableEq T] [DecidableEq I]
    [Fintype T] [Fintype I] [Field K] [DecidableEq K] :=
  Event T I K ⊕ Lower T I K

def ticks (c : Device T I) : Instruction T I K → ℕ
  | .inl e => charge c e
  | .inr (.one _) => 1
  | .inr (.run j) => (ShellCode.replay j).cost

def elapsed (c : Device T I) (l : List (Instruction T I K)) : ℕ := (l.map (ticks c)).sum

def expand (c : Device T I) : Event T I K → List (Instruction T I K)
  | .call (.block cap d F) =>
    let z := HI.Code.standard c.tt c.ii
    let r := ShellCode.run z.axis c.tt c.ii z.reserve 0 c.g.thin cap d F
    r.tape.map .inr
  | e => [.inl e]

def inlineAll (c : Device T I) (l : List (Event T I K)) := l.flatMap (expand c)

theorem lower_time (c : Device T I) (l : List (Lower T I K)) :
    elapsed c (l.map .inr) = ShellCode.time l := by
  have eq : (ticks (K:=K) c) ∘ Sum.inr = (ShellCode.cost : Lower T I K → ℕ) := by
    funext u
    cases u with
    | one _ => rfl
    | run j => exact congrArg Result.cost (ShellCode.replay_ok j)
  simp only [elapsed,ShellCode.time,List.map_map,eq]

private theorem shadow (c : Device T I) (e : Event T I K) :
    elapsed c [.inl e] = charge c e := rfl

theorem expand_time (c : Device T I) (e : Event T I K) :
    elapsed c (expand c e) = charge c e := by
  cases e with
  | one _ => simp only [expand,shadow]
  | call j =>
    cases j with
    | block cap d F =>
      let z := HI.Code.standard c.tt c.ii
      simp only [expand,lower_time,charge,dispatch]
      exact ShellCode.pay (ShellCode.run_ok z.axis c.tt c.ii z.reserve 0 c.g.thin cap d F)
    | _ => simp only [expand,shadow]

theorem inline_time (c : Device T I) (l : List (Event T I K)) :
    elapsed c (inlineAll c l) = bill c l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have add (a b : List (Instruction T I K)) :
        elapsed c (a ++ b) = elapsed c a + elapsed c b := by
      simp only [elapsed,List.map_append,List.sum_append]
    change elapsed c (expand c e ++ inlineAll c l) = charge c e + bill c l
    rw [add,expand_time,ih]

def exposed : Instruction T I K → Prop
  | .inl (.call (.block _ _ _)) => False
  | _ => True

theorem inline_complete (c : Device T I) (l : List (Event T I K)) :
    ∀ e ∈ inlineAll c l, exposed e := by
  intro e h
  obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp h
  cases u with
  | one a =>
    simp only [expand,List.mem_singleton] at hu
    subst e
    trivial
  | call j =>
    cases j with
    | block a b f =>
      rw [expand] at hu
      obtain ⟨v,_,hv⟩ := List.mem_map.mp hu
      subst e
      trivial
    | _ =>
      simp only [expand,List.mem_singleton] at hu
      subst e
      trivial

/-- A costed fixed-table task. At the short-layer invocation the tape contains
the actual B0 driver instead of the original aggregate B0 call. -/
def executed {A : Type} (c : Device T I) (v : Trace T I K A) (a : A) (t : ℕ) :=
  v.value = a ∧ elapsed c (inlineAll c v.events) = t

theorem first_run_iff (c : Device T I) (M : Table T I K) (live : Finset T)
    (a : Option (Fixed.Move T I)) (t : ℕ) :
    Fixed.firstTask c.g c.tt c.ii (M,live) a t ↔
      executed c (search c M live 1) a t := by
  rw [firstTask_iff, executed, inline_time]

theorem solve_run_iff (c : Device T I) (M : Table T I K) (live : Finset T) (cap : ℕ)
    (a : Fixed.Answer T I) (t : ℕ) :
    Fixed.task c.g c.tt c.ii (M,live,cap) a t ↔
      executed c (loop c cap M live cap) a t := by
  rw [task_iff, executed, inline_time]

end
end FastLDMI.FixedFrames
