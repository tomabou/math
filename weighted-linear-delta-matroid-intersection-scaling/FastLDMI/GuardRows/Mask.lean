import FastLDMI.Window.Cells.Cross
import FastLDMI.Execution.Steps.Events

/-! Retain a bit for every column tested by a hub's complement scan. -/

namespace FastLDMI.GuardRows
open LDMI Gliding Finset Steps
open MM (Result)
open scoped Matrix

noncomputable section
variable {V U K : Type}

structure Index (V : Type) where
  columns : List V
  enabled : V → Bool

variable [DecidableEq V]

/-- The list spine and bit table are built in the same pass. The initial
    contents of the bit table are arbitrary, including in the empty case. -/
def scan (C : Finset V) (m : V → V) (h : V) (old : V → Bool) :
    List V → Evaluation (Index V)
  | [] => ⟨⟨[],old⟩,[.branch,.allocate,.literal]⟩
  | i::l =>
    let t := scan C m h old l
    let b := decide (i ∈ C ∧ m i ≠ h)
    let pushed := i :: t.value.columns
    let xs := if b then pushed else t.value.columns
    ⟨⟨xs,Function.update t.value.enabled i b⟩,
      [.branch,.load,.load,.jump] ++ t.events ++
      [.load,.fetch,.fetch,.compare,.arithmetic,.store,.allocate,.store,
       .store,.branch,.load,.index,.store,.store,.store,.jump]⟩

theorem scan_ok (C : Finset V) (m : V → V) (h : V) (old : V → Bool) (l : List V) :
    (scan C m h old l).value.columns = (Cells.complement C m h l).value ∧
    (scan C m h old l).events.length = (Cells.complement C m h l).cost ∧
    ∀ j ∈ l, (scan C m h old l).value.enabled j = decide (j ∈ C ∧ m j ≠ h) := by
  induction l with
  | nil => exact ⟨rfl,rfl,by simp⟩
  | cons i l ih =>
    rw [scan,Cells.complement]
    refine ⟨by simp only [decide_eq_true_eq,ih.1],?_,?_⟩
    · simp only [List.length_append,List.length_cons,List.length_nil,ih.2.1]
      change 4 + (Cells.complement C m h l).cost + 16 =
        (Cells.complement C m h l).cost + 20
      omega
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | h'
      · simp
      · by_cases a : j = i
        · subst j
          simp
        · exact (Function.update_of_ne a _ _).trans (ih.2.2 j h')

def group (C : Finset V) (m : V → V) (old : V → V → Bool)
    (l : List V) (h : V) : Result (Index V) :=
  let z := scan C m h (old h) l
  ⟨z.value,z.events.length⟩

def blank (v : Axis V) : Result (V → Bool) := Cells.tab v fun _ => ⟨false,2⟩

def groups (v : Axis V) (C : Finset V) (m : V → V) (H : Finset V)
    (old : V → V → Bool) (off : V → Bool) :=
  Cells.tab v (Cells.ifHere H (group C m old v.indices) ⟨[],off⟩)

variable [Fintype V]

theorem blank_cost (v : Axis V) (K : Type) [Zero K] :
    (blank v).cost = (Cells.zeroes v K).cost := by
  rw [blank,Cells.zeroes,Cells.tab_cost,Cells.tab_cost]
  rfl

theorem groups_cost (v : Axis V) (C : Finset V) (m : V → V) (old : V → V → Bool) :
    (groups v C m (Cells.hubs C m) old (blank v).value).cost =
    (Cells.lists v C m).cost := by
  rw [groups,Cells.lists,Cells.tab_if,Cells.tab_if]
  exact congrArg (_ + ·) (sum_congr rfl fun h _ => (scan_ok C m h (old h) v.indices).2.1)

theorem groups_at (v : Axis V) (C : Finset V) (m : V → V) (old : V → V → Bool) (h : V) :
    let t := (groups v C m (Cells.hubs C m) old (blank v).value).value h
    t.columns = (Cells.lists v C m).value h ∧
    ∀ j, (t.enabled j = true ↔ j ∈ t.columns) ∧ (j ∈ t.columns → j ∈ C ∧ m j ≠ h) := by
  dsimp only [groups,Cells.lists]
  rw [Cells.tab_at,Cells.tab_at]
  by_cases p : h ∈ Cells.hubs C m
  · rw [Cells.ifHere_eq _ _ _ _ p,Cells.ifHere_eq _ _ _ _ p]
    have u := scan_ok C m h (old h) v.indices
    refine ⟨u.1,fun j => ?_⟩
    simp [group,u.1,u.2.2 j (v.contains j),(Cells.complement_list ..).1,v.contains]
  · rw [Cells.ifHere,if_neg p,Cells.ifHere,if_neg p]
    simp [blank,Cells.tab_at]

end
end FastLDMI.GuardRows
