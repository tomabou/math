import FastLDMI.HI.Code.Patch

/-! Scalar actions and one-write loops for the persistent HI matrix. -/

namespace FastLDMI.Audit.OverlaySteps
open HI HI.Code LDMI

inductive Op
  | read | write | compare | branch | index | advance | call | ret
  | alloc | openLoop | test | closeLoop | add | sub | mul | neg | zero | div | inv
  | boolean | literal | tag
  deriving DecidableEq

structure Log (A : Type) where
  value : A
  tape : List Op

variable {U A B : Type}
abbrev Log.time (p : Log A) := p.tape.length

/-- Read the two timestamps before choosing the row or the column. -/
def fetch (P : Overlay U A) (i j : U) : Log A :=
  let a := P.stamp i
  let b := P.stamp j
  let v := if b ≤ a then (P.row i) j else (P.col j) i
  ⟨v,[.read,.read,.compare,.branch,.read,.read]⟩

theorem fetch_live (P : Overlay U A) (i j : U) :
    (fetch P i j).value = P.read i j ∧ (fetch P i j).time = 6 := ⟨rfl,rfl⟩

theorem fetch_exact {P : Overlay U A} {a : Mat U A} (h : P.Represents a) (i j : U) :
    (fetch P i j).value = a i j ∧ (fetch P i j).time = 6 := by
  rw [←h.2]
  exact fetch_live P i j

variable [DecidableEq U]

/-- Recursive calls carry the current destination. It can start with any
old contents. No read from the destination before writing a cell. -/
def writeEach (p : U → Log A) : List U → (U → A) → Log (U → A)
  | [], dst => ⟨dst,[.closeLoop]⟩
  | i::is, dst =>
    let y := p i
    let t := writeEach p is (Function.update dst i y.value)
    ⟨t.value,.index :: y.tape ++ [.write,.advance,.test] ++ t.tape⟩

def fill (d : Axis U) (p : U → Log A) (stale : U → A) : Log (U → A) :=
  let t := writeEach p d.indices stale
  ⟨t.value,[.alloc,.openLoop,.test] ++ t.tape⟩

theorem writeEach_time (p : U → Log A) (l : List U) (dst : U → A) :
    (writeEach p l dst).time = 1 + (l.map (fun i => (p i).time + 4)).sum := by
  induction l generalizing dst with
  | nil => rfl
  | cons i l ih =>
    simp only [Log.time,writeEach,List.length_append,List.length_cons,List.length_nil,
      List.map_cons,List.sum_cons] at *
    rw [ih]; omega

theorem writeEach_cell (p : U → Log A) (l : List U) (dst : U → A) (i : U) :
    (writeEach p l dst).value i = if i ∈ l then (p i).value else dst i := by
  induction l generalizing dst with
  | nil => simp [writeEach]
  | cons j l ih =>
    by_cases h : i = j
    · subst j; simp [writeEach,ih]
    simp [writeEach,ih,h]

theorem fill_exact [Fintype U] (d : Axis U) (p : U → Log A) (stale : U → A) :
    (fill d p stale).value = (fun i => (p i).value) ∧
    (fill d p stale).time = visit d.indices (fun i => (p i).time) := by
  constructor
  · funext i
    have h : i ∈ d.indices := by rw [←List.mem_toFinset,d.complete]; exact Finset.mem_univ _
    simp [fill,writeEach_cell,h]
  have := writeEach_time p d.indices stale
  simp only [Log.time,fill,List.length_append,List.length_cons,List.length_nil,visit] at *
  omega

end FastLDMI.Audit.OverlaySteps
