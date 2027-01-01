import FastLDMI.GuardRows.Read

/-! Fresh backing rows with a shared mask per represented child. -/

namespace FastLDMI.GuardRows
open LDMI Gliding Finset Steps
open MM (Result)
open scoped Matrix

noncomputable section
variable {V U K : Type}

/-- Arbitrary old contents of distinct reserved arrays. These are not
    initialized by a loop and are independent of the input matrix. -/
structure Scratch (V K : Type) where
  bits : V → V → Bool
  data : V → V → K
  empty : V → K

variable [DecidableEq V]

def makeLine (A : Matrix V V K) (m : V → V) (g : V → Index V)
    (old : V → V → K) (i : V) : Result (Line V K) :=
  let child := g (m i)
  let a := Cells.copy A i (old i) child.columns
  ⟨⟨child.enabled,a.value⟩,a.cost+12⟩

def lines (v : Axis V) (C : Finset V) (m : V → V) (A : Matrix V V K)
    (g : V → Index V) (off : V → Bool) (old : Scratch V K) :=
  Cells.tab v (Cells.ifHere C (makeLine A m g old.data) ⟨off,old.empty⟩)

def build (v : Axis V) (C : Finset V) (m : V → V) (A : Matrix V V K) (old : Scratch V K) :
    Result (V → Line V K) :=
  let h := Cells.heads v C m
  let t := blank v
  let g := groups v C m h.value old.bits t.value
  let p := lines v C m A g.value t.value old
  ⟨p.value,h.cost+g.cost+t.cost+p.cost+32⟩

theorem copy_off (A : Matrix V V K) (i j : V) (init : V → K) (l : List V)
    (u : j ∉ l) : (Cells.copy A i init l).value j = init j := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    rw [Cells.copy]
    simp only [List.mem_cons,not_or] at u
    exact (Function.update_of_ne u.1 _ _).trans (ih u.2)

variable [Fintype V]

theorem selected (v : Axis V) (C : Finset V) (m : V → V) (A : Matrix V V K)
    (old : Scratch V K) (i j : V) :
    ((build v C m A old).value i).enabled j = true ↔
      i ∈ C ∧ j ∈ (Cells.lists v C m).value (m i) := by
  simp only [build,Cells.heads_val,lines,Cells.tab_at]
  by_cases p : i ∈ C
  · rw [Cells.ifHere_eq _ _ _ _ p]
    have g := groups_at v C m old.bits (m i)
    rw [←g.1,and_iff_right p]
    exact (g.2 j).1
  · rw [Cells.ifHere,if_neg p]
    simp [p,blank,Cells.tab_at]

theorem selected_value [Field K] (v : Axis V) (C : Finset V) (m : V → V) (A : Matrix V V K)
    (old : Scratch V K) (i j : V)
    (h : ((build v C m A old).value i).enabled j = true) :
    ((build v C m A old).value i).entries j = A i j := by
  obtain ⟨p,q⟩ := (selected v C m A old i j).mp h
  simp only [build,Cells.heads_val,lines,Cells.tab_at,Cells.ifHere_eq _ _ _ _ p,makeLine]
  apply Cells.copy_on
  rw [(groups_at v C m old.bits (m i)).1]
  exact q

end
end FastLDMI.GuardRows
