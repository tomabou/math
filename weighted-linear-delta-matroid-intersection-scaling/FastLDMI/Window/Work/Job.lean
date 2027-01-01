import FastLDMI.Window.Work.Audit

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j h : V} {l w : List V} {n k : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}

/-! # The paid execution of one job -/

inductive Job where
  | skip | wake | examine

namespace Agenda

def job (Q : Agenda V) (m : V → V) (d : Desk V K) (i : V) :=
  let k := d.mode m i
  if Q.mask i then
    if k = .off then
      if (d.memo i).isSome then Job.wake else Job.skip
    else if d.stamp i = 0 ∧ (k = .pin ∧ m i = i ∨ k = .full ∧ d.tag m i ≠ i) then
      Job.examine
    else Job.skip
  else Job.skip

def ignite (Q : Agenda V) (m : V → V) (d : Desk V K) (i : V) (l : List V) :=
  let x := d.wake m i (d.memo i) (d.memo (m i))
  let z := push (Q.family (m i)) l
  (⟨some (x.value,z.value),x.cost+z.cost+steps [
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.jump,.read,.write,
    .read,.read,.read,.read,.read,.read,.jump,.read,.write,.read,.read,.write,.write,
    .write]⟩ : Result (Option (Desk V K × List V)))

def confirm [DecidableEq K] (Q : Agenda V) (e : Bank V K) (p : Keys V)
    (d : Desk V K) (i : V) (l : List V) (r : K) :=
  let x := d.post e p Q.assist i r
  let z := push Q.assist l
  (⟨some (x.value,z.value),x.cost+z.cost+steps [
    .read,.read,.read,.read,.read,.read,.read,.jump,.read,.write,.read,.read,
    .read,.jump,.read,.write,.read,.read,.write,.write,.write]⟩ :
      Result (Option (Desk V K × List V)))

def collapse (Q : Agenda V) (m : V → V) (d : Desk V K) (i : V) (a : Option V) :=
  let x := d.resolve m Q.index i a
  (⟨some (x.value,Q.jobs),x.cost+steps [
    .read,.read,.read,.read,.read,.read,.jump,.read,.read,.read,.write,.write,.write]⟩ :
      Result (Option (Desk V K × List V)))

def examine [DecidableEq K] (Q : Agenda V) (e : Bank V K) (p : Keys V)
    (d : Desk V K) (i : V) (l : List V) :=
  let r := d.measure e i
  let x := d.collision e p i r.value
  let z := match x.value with
    | none => Q.confirm e p d i l r.value
    | some a => Q.collapse e.hub d i a
  (⟨z.value,r.cost+x.cost+z.cost+steps [
    .read,.read,.read,.jump,.read,.write,.read,.read,.read,.read,.read,.jump,.read,.write,
    .read,.jump,.read,.read,.read,.read,.read,.read,.read,.jump,.read,.write]⟩ :
      Result (Option (Desk V K × List V)))

def task [DecidableEq K] (Q : Agenda V) (e : Bank V K) (p : Keys V)
    (d : Desk V K) (i : V) (l : List V) :=
  let x : Result (Option (Desk V K × List V)) := match Q.job e.hub d i with
    | .skip => ⟨none,steps [.write]⟩
    | .wake => Q.ignite e.hub d i l
    | .examine => Q.examine e p d i l
  (⟨x.value,x.cost+steps [
    .read,.read,.read,.read,.read,.read,.jump,.read,.read,.jump,.read,.read,.write,
    .read,.read,.read,.jump,.read,.read,.jump,.read,.read,.read,.jump,.read,.jump,
    .read,.read,.read,.read,.jump,.read,.jump,.read,.read,.read,.read,.jump,.read,.jump,
    .read,.read,.read,.jump,.read,.jump,.read,.write,.read,.jump,.read,.jump,.read,.read,
    .read,.read,.read,.read,.read,.jump,.read,.write]⟩ : Result (Option (Desk V K × List V)))

end Agenda

def Appropriate (D : Data V K) (s : State V K) (P : Finset V) (i : V) : Job → Prop
  | .skip => i ∈ P → ¬(s.starts i ∨ s.waits D i)
  | .wake => i ∈ P ∧ s.starts i
  | .examine => i ∈ P ∧ s.waits D i

end
end FastLDMI.Gliding
