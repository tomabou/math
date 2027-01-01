import FastLDMI.Window.Relay.Signal
import FastLDMI.Execution.Steps.Events

/-!
# Full-axis initialization for Relay.markAll

The empty part of Relay.indicate denotes the all-false array. Realize it
within the whole caller's budget by clearing one cell per address of its
supplied index, starting with completely arbitrary array contents. The
second pass need not compare a mask or search a list for a match.
-/
namespace FastLDMI.Gliding.Relay.Emit
open DTree Arms.Dag FastLDMI.Steps
noncomputable section

variable {V K : Type} [DecidableEq V] [Field K] [DecidableEq K]
  {l : List V} (old : V → Bool) (d : Desk V K) (r : V → V)

def clear : List V → Evaluation (V → Bool)
  | [] => ⟨old,[.branch]⟩
  | i::t =>
    let c := clear t
    ⟨Function.update c.value i false,[.branch,.load,.load] ++ c.events ++
      [.literal,.store,.jump]⟩

theorem clear_off (i : V) (h : i ∈ l) : (clear old l).value i = false := by
  induction l with
  | nil => cases h
  | cons j l ih =>
    rw [clear]
    cases List.mem_cons.mp h with
    | inl h => subst j; exact Function.update_self ..
    | inr h =>
      by_cases m : i = j
      · subst j; exact Function.update_self ..
      exact (Function.update_of_ne m _ _).trans (ih h)

theorem clear_cost (l : List V) : (clear old l).events.length = 1+6*l.length := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [clear,List.length_append,List.length_cons,List.length_nil,ih]
    omega

def signal (i : V) : Evaluation (Option V) :=
  if 0 < d.stamp i then
    if d.coeff i = 0 then
      ⟨none,[.load,.fetch,.compare,.branch,.load,.fetch,.zero,.branch,.literal]⟩
    else
      let j := r i
      let x := (d.owner j).getD j
      let y := (d.side i).getD i
      ⟨if x = y then none else some y,
        [.load,.fetch,.compare,.branch,.load,.fetch,.zero,.branch,.load,.fetch,
         .load,.fetch,.tag,.branch,.load,.load,.fetch,.tag,.branch,.load,
         .compare,.branch,.store]⟩
  else ⟨none,[.load,.fetch,.compare,.branch,.literal]⟩

theorem signal_ok (i : V) :
    (signal d r i).value = (if record d r i then some (d.source i) else none) ∧
    (signal d r i).events.length ≤ 23 := by
  by_cases s : 0 < d.stamp i
  · by_cases t : d.coeff i = 0
    · simp [signal,record,s,t]
    by_cases p : (d.owner (r i)).getD (r i) = (d.side i).getD i <;>
      simp [signal,record,s,t,Desk.tag,Desk.source,leader,p]
  simp [signal,record,s]

def scatter : List V → Evaluation (V → Bool)
  | [] => ⟨old,[.branch]⟩
  | i::l =>
    let c := scatter l
    let a := signal d r i
    match a.value with
    | none => ⟨c.value,[.branch,.load,.load] ++ c.events ++ a.events ++ [.tag,.branch,.jump]⟩
    | some j => ⟨Function.update c.value j true,
        [.branch,.load,.load] ++ c.events ++ a.events ++ [.tag,.branch,.load,.store,.jump]⟩

theorem scatter_ok (l : List V) :
    (scatter (fun _ => false) d r l).value = (indicate d r l).value ∧
    (scatter (fun _ => false) d r l).events.length ≤ 1+31*l.length := by
  induction l with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons i l ih =>
    obtain ⟨v,c⟩ := ih
    obtain ⟨m,g⟩ := signal_ok d r i
    by_cases h : record d r i <;>
      simp only [scatter,indicate,m,h,if_true,if_false,v,List.length_append,
        List.length_cons,List.length_nil,true_and] <;> omega

theorem indicate_cost (l : List V) : (indicate d r l).cost = 3+37*l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [indicate]
    change (indicate d r l).cost + 37 = _
    rw [ih,List.length_cons]
    omega

def publish (v : Index V) : Evaluation (V → Bool) :=
  let t := clear old v.list
  let z := scatter t.value d r v.list
  ⟨z.value,[.load,.allocate,.jump] ++ t.events ++ [.load,.jump] ++ z.events ++ [.store]⟩

theorem publish_ok (v : Index V) :
    (publish old d r v).value = (markAll v d r).value ∧
    (publish old d r v).events.length ≤ (markAll v d r).cost := by
  have t : (clear old v.list).value = fun _ => false :=
    funext fun i => clear_off old i (v.contains i)
  obtain ⟨z,k⟩ := scatter_ok d r v.list
  simp only [publish,t,markAll,z,clear_cost,indicate_cost,List.length_append,
    List.length_cons,List.length_nil,steps,Index.len,true_and]
  omega

end
end FastLDMI.Gliding.Relay.Emit
