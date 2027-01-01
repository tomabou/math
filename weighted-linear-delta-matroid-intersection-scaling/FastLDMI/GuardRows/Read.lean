import FastLDMI.GuardRows.Mask
import FastLDMI.Pulse.Matrix

/-! A guarded scalar access at the standard matrix entry price. -/

namespace FastLDMI.GuardRows
open LDMI Gliding Finset Steps
open MM (Result)
open scoped Matrix

noncomputable section
variable {V U K : Type}

structure Line (V K : Type) where
  enabled : V → Bool
  entries : V → K

/-- Branch before fetching the data address. The row has two references. -/
def lookup [Zero K] (r : V → Line V K) (i j : V) : Evaluation K :=
  let h := r i
  if h.enabled j then
    ⟨h.entries j,[.fetch,.load,.fetch,.branch,.load,.fetch]⟩
  else
    ⟨0,[.fetch,.load,.fetch,.branch,.literal,.store]⟩

def view [Zero K] (r : V → Line V K) : Matrix V V K :=
  Matrix.of fun i j => if (r i).enabled j then (r i).entries j else 0

theorem lookup_ok [Zero K] (r : V → Line V K) (i j : V) :
    (lookup r i j).Emits (view r i j) 6 := by
  unfold Evaluation.Emits lookup view
  simp only [Matrix.of_apply]
  split <;> exact ⟨rfl,rfl⟩

def read [Zero K] (r : V → Line V K) (i j : V) : Pulse K :=
  let a := lookup r i j
  Pulse.invoke ⟨a.value,a.events.length⟩

theorem read_eq [Zero K] (r : V → Line V K) (i j : V) :
    read r i j = Pulse.cell (view r) i j := by
  obtain ⟨a,b⟩ := lookup_ok r i j
  simp only [read,a,b]
  rfl

theorem read_ok [Zero K] (r : V → Line V K) (i j : V) :
    (read r i j).val = view r i j ∧ (read r i j).time = 7 := by
  rw [read_eq]
  exact ⟨rfl,rfl⟩

/-- The representation carries references. Exposing a view is only a
    specification map, with no traversal and no conversion to dense form. -/
def expose [Zero K] (p : Result (V → Line V K)) : Result (Matrix V V K) :=
  ⟨view p.value,p.cost⟩

end
end FastLDMI.GuardRows
