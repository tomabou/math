import FastLDMI.Window.Relay.Choose

/-! # A fresh array with the addresses of the writes in order -/

namespace FastLDMI.Gliding.Columns
open DTree MM Motion Star Scan Polar Bundle Arbor
noncomputable section
set_option maxHeartbeats 210000
set_option synthInstance.maxSize 2100
set_option maxRecDepth 2800

/-- The tags on loads distinguish the input tables. An index shown in
a read event is the one used to produce the value. -/
inductive Touch (V : Type) where
  | load | save | alloc | call | ret | test | branch | tag | untag | advance
  | loadIndex (i : V)
  | formLeft (i : V)
  | hub (i : H V)
  | owner (i : H V)
  | kind (i : H V)
  | marked (i : V)
  | write (i : V)

structure Run (V A : Type) where
  value : A
  log : List (Touch V)

variable {V A : Type}

def written : Touch V → Option V
  | .write i => some i
  | _ => none

def header (i : V) : List (Touch V) := [.test,.branch,.loadIndex i,.advance,.call]

def start : List (Touch V) := [.test,.branch,.alloc,.ret]

/-- A blank entry is never inspected. The frame retains the computed
value until the rest of the fresh array is available for updating. -/
def cells [DecidableEq V] (p : V → Run V A) : List V → Run V (V → Option A)
  | [] => ⟨fun _ => none,start⟩
  | i::l =>
    let a := p i
    let r := cells p l
    ⟨Function.update r.value i (some a.value),
      header i ++ a.log ++ r.log ++ [.write i,.ret]⟩

variable [DecidableEq V] (p : V → Run V A)

theorem access {l : List V} (i : V) (h : i ∈ l) :
    (cells p l).value i = some (p i).value := by
  induction l with
  | nil => cases h
  | cons j l ih =>
    rw [cells]
    dsimp only
    by_cases a : i = j
    · subst i
      rw [Function.update_self]
    · rw [Function.update_of_ne a]
      exact ih ((List.mem_cons.mp h).resolve_left a)

theorem stores (h : ∀ i, (p i).log.filterMap written = []) (l : List V) :
    (cells p l).log.filterMap written = l.reverse := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [cells,header,List.filterMap_append,written,h i,ih]

theorem cell_fee {k : ℕ} (h : ∀ i, (p i).log.length = k) (l : List V) :
    (cells p l).log.length = 4 + (7 + k) * l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [cells,List.length_append,List.length_cons,List.length_nil,header,
      h i,ih,Nat.mul_succ]
    omega

end
end FastLDMI.Gliding.Columns

