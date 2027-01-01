import FastLDMI.Execution.Expression.Reduce

/-! A tree stores eight handles and an initial state stores four. Fields are supplied by preceding evaluations. -/

namespace FastLDMI.Steps
open Numeric Numeric.Entry Numeric.Entry.Code Evaluation
variable {K A B C I V T : Type}

def entryTree (a b : Evaluation (Finset V)) (c d : Evaluation (V → V))
    (e : Evaluation (V → Bool)) (f : Evaluation (V → V → Bool))
    (g : Evaluation (T → V)) (h : Evaluation (V → ℕ)) :
    Evaluation (Tree T V) :=
  ⟨⟨a.value,b.value,c.value,d.value,e.value,f.value,g.value,h.value⟩,
    a.events ++ b.events ++ c.events ++ d.events ++ e.events ++ f.events ++ g.events ++
      h.events ++ [.store,.store,.store,.store,.store,.store,.store,.store]⟩

theorem entryTree_exact {a b : Evaluation (Finset V)} {c d : Evaluation (V → V)}
    {e : Evaluation (V → Bool)} {f : Evaluation (V → V → Bool)}
    {g : Evaluation (T → V)} {h : Evaluation (V → ℕ)}
    {v w : Finset V} {l r : V → V} {s : V → Bool}
    {u : V → V → Bool} {p : T → V} {k : V → ℕ}
    {j₁ j₂ j₃ j₄ j₅ j₆ j₇ j₈ : ℕ}
    (p₁ : a.Emits v j₁) (p₂ : b.Emits w j₂) (p₃ : c.Emits l j₃) (p₄ : d.Emits r j₄)
    (p₅ : e.Emits s j₅) (p₆ : f.Emits u j₆) (p₇ : g.Emits p j₇) (p₈ : h.Emits k j₈) :
    (entryTree a b c d e f g h).Emits ⟨v,w,l,r,s,u,p,k⟩ (j₁+j₂+j₃+j₄+j₅+j₆+j₇+j₈+8) := by
  constructor
  · simp only [entryTree,p₁.1,p₂.1,p₃.1,p₄.1,p₅.1,p₆.1,p₇.1,p₈.1]
  simp only [entryTree,List.length_append,p₁.2,p₂.2,p₃.2,p₄.2,p₅.2,p₆.2,p₇.2,p₈.2]
  rfl

def entryInitial (a : Evaluation (Tree T V)) (b : Evaluation (I → V))
    (c : Evaluation (LDMI.Mat (Axes T I) K)) (d : Evaluation (Axes T I → ℤ)) :
    Evaluation (Initial T V I K) :=
  ⟨⟨a.value,b.value,c.value,d.value⟩,
    a.events ++ b.events ++ c.events ++ d.events ++ [.store,.store,.store,.store]⟩

theorem entryInitial_exact {a : Evaluation (Tree T V)} {b : Evaluation (I → V)}
    {c : Evaluation (LDMI.Mat (Axes T I) K)} {d : Evaluation (Axes T I → ℤ)}
    {t : Tree T V} {s : I → V} {w : LDMI.Mat (Axes T I) K} {p : Axes T I → ℤ}
    {j₁ j₂ j₃ j₄ : ℕ}
    (p₁ : a.Emits t j₁) (p₂ : b.Emits s j₂)
    (p₃ : c.Emits w j₃) (p₄ : d.Emits p j₄) :
    (entryInitial a b c d).Emits ⟨t,s,w,p⟩ (j₁+j₂+j₃+j₄+4) := by
  constructor
  · simp only [entryInitial,p₁.1,p₂.1,p₃.1,p₄.1]
  simp only [entryInitial,List.length_append,p₁.2,p₂.2,p₃.2,p₄.2]
  rfl

end FastLDMI.Steps
