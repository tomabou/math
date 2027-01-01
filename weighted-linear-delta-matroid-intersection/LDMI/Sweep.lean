import Mathlib.Data.Finset.Card
/-! Scans use one fixed enumeration of the index type. -/
namespace LDMI
structure Sweep (V : Type*) where
  seq : List V
  all : ∀ i, i ∈ seq

namespace Sweep
variable {V : Type*} (w : Sweep V)

def pick (p : V → Bool) (x : V) : V :=
  w.seq.foldl (fun a i => if p i then i else a) x

theorem pick_aux (p : V → Bool) (s : List V) (x : V)
    (h : p x ∨ ∃ i ∈ s, p i) : p (s.foldl (fun a i => if p i then i else a) x) := by
  induction s generalizing x with
  | nil => simpa using h
  | cons i s ih =>
    rw [List.foldl_cons]
    apply ih
    simp only [List.mem_cons] at h
    split <;> grind

theorem hit {p : V → Bool} (x : V) (h : ∃ i, p i) : p (w.pick p x) :=
  pick_aux p w.seq x (Or.inr (h.imp fun i hi => ⟨w.all i,hi⟩))

end Sweep
end LDMI
