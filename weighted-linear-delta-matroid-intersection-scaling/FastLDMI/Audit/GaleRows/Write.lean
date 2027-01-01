import FastLDMI.Gale.Trim
import FastLDMI.Execution.Steps.Events

/-! An overwrite that never inspects the previous scalar. The list may repeat keys. -/

namespace FastLDMI.Audit.GaleRows
open LDMI MM Steps
noncomputable section

variable {V K : Type} [DecidableEq V] [Field K]

def ticks (l : List Event) : ℕ := l.length

variable {A : Type}

/-- Each list step gets the next key and tail, calls the writer with the
key and its local arguments, stores the result and advances the cursor. -/
def write (p : V → Pulse A) : List V → (V → A) → Result (V → A)
  | [], x => ⟨x, ticks [.tag,.branch]⟩
  | i :: l, x =>
    let y := p i
    let tail := write p l (Function.update x i y.val)
    ⟨tail.value, ticks [.tag,.branch,.load,.load,.load,.load,.load,.load,.jump] +
      y.time + ticks [.load,.load,.load,.store,.store,.load,.jump] + tail.cost⟩

theorem write_value (p : V → Pulse A) (l : List V) (x : V → A) (i : V) :
    (write p l x).value i = if i ∈ l then (p i).val else x i := by
  induction l generalizing x with
  | nil => simp [write]
  | cons j l ih =>
    rw [write]
    simp only [ih,List.mem_cons]
    by_cases h : i = j
    · subst j
      simp
    · simp [h]

/-- The saved final transfer will pay for one bit-store on every row. -/
theorem write_time (p : V → Pulse A) (l : List V) (x y : V → A) :
    (write p l x).cost + 1 = (Pulse.edit l y (fun j _ => p j)).time := by
  induction l generalizing x y with
  | nil => rfl
  | cons i l ih =>
    have w := ih (Function.update x i (p i).val) (Function.update y i (p i).val)
    change 9 + (p i).time + 7 + (write p l (Function.update x i (p i).val)).cost + 1 =
      2 + (2 + (2 + ((3 + 1 + ((p i).time + 1 + 4)) + 1 +
        (Pulse.edit l (Function.update y i (p i).val) (fun j _ => p j)).time)))
    omega

theorem edit_value (p : V → Pulse A) (l : List V) (x : V → A) (i : V) :
    (Pulse.edit l x (fun j _ => p j)).val i = if i ∈ l then (p i).val else x i := by
  induction l generalizing x with
  | nil => simp [Pulse.edit,Pulse.walk]
  | cons j l ih =>
    change (Pulse.edit l (Function.update x j (p j).val) (fun k _ => p k)).val i = _
    simp only [ih,List.mem_cons]
    by_cases h : i = j
    · subst j
      simp
    · simp [h]

end
end FastLDMI.Audit.GaleRows
