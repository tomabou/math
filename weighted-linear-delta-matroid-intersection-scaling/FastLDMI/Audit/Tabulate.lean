import FastLDMI.MM.Core
import Mathlib.Logic.Function.Basic

/-!
A single pass over the index interval produces all cells and the exact
clock of MM.tabulate. The loop stores a single output per iteration.
The proof permits arbitrary initial cells. In particular, no operation
initializes a vector by freely applying a function to every position.
-/
namespace FastLDMI.Audit.Tabulate
open MM

variable {A : Type} {n : Nat}

def loop (f : Fin n → Result A) (a : Fin n → Option A) :
    List (Fin n) → Result (Fin n → Option A)
  | [] => ⟨a,1⟩
  | i::l =>
    let y := loop f a l
    let z := f i
    ⟨Function.update y.value i (some z.value),1+z.cost+1+1+y.cost⟩

theorem loop_time (f : Fin n → Result A) (a : Fin n → Option A) (l : List (Fin n)) :
    (loop f a l).cost = visits (fun i => (f i).cost) l := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [loop,visits]; exact congrArg (_ + ·) ih

theorem loop_at (f : Fin n → Result A) (a : Fin n → Option A) (l : List (Fin n))
    (i : Fin n) (h : i ∈ l) : (loop f a l).value i = some (f i).value := by
  induction l with
  | nil => cases h
  | cons j l ih =>
    by_cases b : i = j
    · subst j; simp [loop]
    rw [loop]
    exact (Function.update_of_ne b _ _).trans (ih ((List.mem_cons.mp h).resolve_left b))

def run (d : Bound n) (f : Fin n → Result A) (a : Fin n → Option A) :
    Result (Fin n → Option A) :=
  match d with
  | ⟨_,rfl⟩ =>
    let y := loop f a (List.finRange n)
    ⟨y.value,1+1+y.cost⟩

theorem exact (d : Bound n) (f : Fin n → Result A) (a : Fin n → Option A) :
    run d f a = ⟨fun i => some ((tabulate d f).value i),(tabulate d f).cost⟩ := by
  rw [d.eq_given]
  simp only [run,tabulate,vec_get,loop_time]
  exact congrArg₂ Result.mk (funext fun i => loop_at f a _ i (List.mem_finRange i)) rfl

end FastLDMI.Audit.Tabulate
