import FastLDMI.Execution.Steps.Events

/-!
# Walking an ordered interval or tagged union

The iteration cursor reads one key at a time, including the closing test.
The only argument passed from one iteration to the next is the accumulator.
-/

open LDMI
namespace FastLDMI.Steps.Evaluation
open Scan.Machine.Code
variable {V B : Type}

def walk (step : B → V → Evaluation B) (a : B) : List V → Evaluation B
  | [] => ⟨a,[.branch]⟩
  | i::is =>
    let b := step a i
    let c := walk step b.value is
    ⟨c.value,[.branch,.fetch] ++ b.events ++ [.store,.index] ++ c.events⟩

theorem walk_exact {step : B → V → Evaluation B} {f : B → V → B} {t : B → V → ℕ}
    (h : ∀ b i, (step b i).Emits (f b i) (t b i)) (a : B) (l : List V) :
    (walk step a l).Emits (l.foldl f a) (rounds f t a l + 1) := by
  induction l generalizing a with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l ih =>
    obtain ⟨e,u⟩ := h a i
    obtain ⟨v,w⟩ := ih (f a i)
    constructor
    · simp only [walk,List.foldl_cons,e,v]
    simp only [walk,e,u,w,List.length_append,List.length_cons,List.length_nil,rounds]
    omega

def accumulate (d : Axis V) (p : Evaluation B) (step : B → V → Evaluation B) :
    Evaluation B :=
  let z := walk step p.value d.indices
  ⟨z.value,p.events ++ [.load,.index,.store] ++ z.events⟩

theorem Emits.accumulate {d : Axis V} {p : Evaluation B} {a : B} {n : ℕ}
    {step : B → V → Evaluation B} {f : B → V → B} {t : B → V → ℕ}
    (h : p.Emits a n) (e : ∀ b i, (step b i).Emits (f b i) (t b i)) :
    (accumulate d p step).Emits (d.indices.foldl f a) (n+4+rounds f t a d.indices) := by
  obtain ⟨u,v⟩ := walk_exact e a d.indices
  constructor
  · simp only [Evaluation.accumulate,h.1,u]
  simp only [Evaluation.accumulate,h.1,h.2,List.length_append,List.length_cons,List.length_nil,v]
  omega

/-- The equality on addresses is equality of finite indices and tags. -/
def addressEq {I : Type} (d : Axis I) : DecidableEq I :=
  match d with
  | .fin _ _ => inferInstance
  | .sum a b =>
    letI := addressEq a
    letI := addressEq b
    inferInstance

theorem independent {f : B → V → B} (t : V → ℕ) (a : B) (l : List V) :
    rounds f (fun _ => t) a l = visits t l := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih => rw [rounds,visits,ih]

end FastLDMI.Steps.Evaluation
