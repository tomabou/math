import FastLDMI.Execution.Steps.Walk

/-!
# One store at each key

A fresh array starts with no initialized cells. Its indexed read after the
loop is justified by all the writes. The final conversion of the type of a
handle is free and has no effect on the data in the cells.
-/

open LDMI
namespace FastLDMI.Steps.Evaluation
open Scan.Machine.Code
variable {V B : Type}

def deposit [DecidableEq V] (p : V → Evaluation B) (m : V → Option B) (i : V) :
    Evaluation (V → Option B) :=
  let b := p i
  ⟨Function.update m i (some b.value),b.events⟩

def store [DecidableEq V] (g : V → B) (m : V → Option B) (i : V) :=
  Function.update m i (some (g i))

theorem fills [DecidableEq V] (g : V → B) (l : List V) (m : V → Option B) (i : V) :
    l.foldl (store g) m i = if i ∈ l then some (g i) else m i := by
  induction l generalizing m with
  | nil => simp
  | cons j l ih =>
    rw [List.foldl_cons,ih]
    by_cases h : i = j
    · subst i; simp [store]
    simp [store,h]

def populate (d : Axis V) (p : V → Evaluation B) : Evaluation (V → Option B) :=
  letI := addressEq d
  accumulate d ⟨fun _ => none,[]⟩ (deposit p)

theorem populate_exact {p : V → Evaluation B} {g : V → B} {c : V → ℕ}
    (d : Axis V) (h : ∀ i, (p i).Emits (g i) (c i)) :
    (populate d p).Emits (fun i => some (g i)) (4 + visits c d.indices) := by
  letI := addressEq d
  have z : ∀ m i, (deposit p m i).Emits (store g m i) (c i) := by
    intro m i
    exact ⟨by simp only [deposit,store,(h i).1],(h i).2⟩
  let q : Evaluation (V → Option B) := ⟨fun _ => none,[]⟩
  have a : q.Emits (fun _ => none) 0 := ⟨rfl,rfl⟩
  have w := Emits.accumulate (d:=d) (t:=fun _ => c) a z
  rw [independent] at w
  have v : d.indices.foldl (store g) (fun _ => none) = fun i => some (g i) := by
    funext i
    rw [fills,if_pos (d.contains i)]
  rw [v] at w
  exact w

theorem written (d : Axis V) (p : V → Evaluation B) (i : V) :
    ((populate d p).value i).isSome := by
  have h : ∀ j, (p j).Emits (p j).value (p j).events.length := fun _ => ⟨rfl,rfl⟩
  rw [(populate_exact d h).1]
  rfl

def array (d : Axis V) (p : V → Evaluation B) : Evaluation (V → B) :=
  let z := populate d p
  ⟨fun i => (z.value i).get (written d p i),z.events⟩

theorem array_exact {p : V → Evaluation B} {g : V → B} {c : V → ℕ}
    (d : Axis V) (h : ∀ i, (p i).Emits (g i) (c i)) :
    (array d p).Emits g (4 + visits c d.indices) := by
  obtain ⟨v,t⟩ := populate_exact d h
  refine ⟨?_,t⟩
  funext i
  apply Option.some.inj
  change some (((populate d p).value i).get (written d p i)) = _
  rw [Option.some_get,v]

theorem unique_write (d : Axis V) (i : V) :
    letI := addressEq d
    d.indices.count i = 1 := by
  letI := addressEq d
  exact List.count_eq_one_of_mem d.nodup (d.contains i)

end FastLDMI.Steps.Evaluation
