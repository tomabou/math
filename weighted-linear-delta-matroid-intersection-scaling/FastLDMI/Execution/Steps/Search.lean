import FastLDMI.Execution.Steps.Repeat
import FastLDMI.Spoke.Main

/-!
# Complete extended first-contact search

The count of repetitions is calculated by a forward pass over the list.
The bound below is on the length of the operation list of the algorithm
that returns the state and the array of field labels.
-/

open LDMI
namespace FastLDMI.Steps.ActiveRow
open Scan Scan.State Spoke

variable {V K : Type} [DecidableEq V] [Fintype V] [Field K] [DecidableEq K]
    {D : Data V K} {M : Model D} {s : State V K} {i j : V} {a : Ledger V}
    {l r : List V} {d : Axis V}

variable {H : Finset V}

def counter (x : ℕ) : List V → Evaluation ℕ
  | [] => ⟨x,[.tag,.branch,.load]⟩
  | _::l =>
    let y := counter (x+3) l
    ⟨y.value,[.tag,.branch,.load,.jump,.load,.jump,.load,.literal,.index,.jump] ++ y.events⟩

omit [DecidableEq V] [Fintype V] in
theorem counter_ok (l : List V) (x : ℕ) :
    let p := Pulse.walk (fun a (_ : V) => Pulse.plus a 3) x l
    (counter x l).Emits p.val p.time := by
  induction l generalizing x with
  | nil => exact ⟨rfl,rfl⟩
  | cons j l ih =>
    obtain ⟨a,b⟩ := ih (x+3)
    dsimp only
    constructor
    · exact a
    simp only [counter,List.length_append,b,Pulse.walk,Pulse.bind_time,
      Pulse.ref,Pulse.plus,List.length_cons,List.length_nil]
    omega

omit [DecidableEq V] [Fintype V] in
theorem tripled (r : List V) :
    Matches (counter 3 r).call (Tick.pulse (triple r)) := (counter_ok r 3).call

noncomputable def search (d : Axis V) (D : Data V K) (l r : List V) :=
  (runScan (Scan.Machine.Code.makeInit d K) D).call.compose fun u =>
  (counter 3 r).call.compose fun n =>
  (passes d D l r n u).compose fun v =>
  (runScan (Scan.Machine.Code.labels d K) (D,v)).call.compose fun a =>
  pack v a

theorem search_exact (d : Axis V) (e : Fan D H) (u : Row H l r) (x : M.Facts) :
    Matches (search d D l r) (Spoke.split d D l r) := by
  unfold search Spoke.split
  refine Matches.thenDo (tick_exact _ _) (Matches.thenDo (tripled r) ?_)
  refine Matches.thenDo (passes_ok d (initial_valid x) e u _) ?_
  exact Matches.thenDo (tick_exact _ _) (pack_ok _ _)

theorem search_spec (d : Axis V) (e : Fan D H) (u : Row H l r) (x : M.Facts) :
    let z := search d D l r
    z.value.1.Closed M ∧ z.value.2 = z.value.1.label D ∧
      z.events.length ≤ 52000*(d.len+1)*(r.length+1) := by
  obtain ⟨a,b⟩ := search_exact d e u x
  dsimp only
  rw [a,b]
  exact split_ok d e u x

end FastLDMI.Steps.ActiveRow
