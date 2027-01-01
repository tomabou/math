import FastLDMI.Execution.Number.Backward

/-! A numerical tree stores eight handles. The event list contains the events of the eight component calculations followed by eight writes. -/

namespace FastLDMI.Steps
open Numeric Numeric.Machine Evaluation
variable {A B : Type} {m n t : ℕ}

def numberTree (a b : Evaluation (Mask m)) (c d : Evaluation (Fin m → Fin m))
    (e : Evaluation (Fin m → Bool)) (f : Evaluation (Fin m → Fin m → Bool))
    (g : Evaluation (Fin t → Fin m)) (h : Evaluation (Fin m → ℕ)) :
    Evaluation (HeapTree t m) :=
  ⟨⟨a.value,b.value,c.value,d.value,e.value,f.value,g.value,h.value⟩,
    a.events ++ b.events ++ c.events ++ d.events ++ e.events ++ f.events ++ g.events ++
      h.events ++ [.store,.store,.store,.store,.store,.store,.store,.store]⟩

theorem numberTree_exact {a b : Evaluation (Mask m)} {c d : Evaluation (Fin m → Fin m)}
    {e : Evaluation (Fin m → Bool)} {f : Evaluation (Fin m → Fin m → Bool)}
    {g : Evaluation (Fin t → Fin m)} {h : Evaluation (Fin m → ℕ)}
    {v w : Mask m} {l r : Fin m → Fin m} {s : Fin m → Bool}
    {u : Fin m → Fin m → Bool} {p : Fin t → Fin m} {k : Fin m → ℕ}
    {j₁ j₂ j₃ j₄ j₅ j₆ j₇ j₈ : ℕ}
    (p₁ : a.Emits v j₁) (p₂ : b.Emits w j₂) (p₃ : c.Emits l j₃) (p₄ : d.Emits r j₄)
    (p₅ : e.Emits s j₅) (p₆ : f.Emits u j₆) (p₇ : g.Emits p j₇) (p₈ : h.Emits k j₈) :
    (numberTree a b c d e f g h).Emits ⟨v,w,l,r,s,u,p,k⟩ (j₁+j₂+j₃+j₄+j₅+j₆+j₇+j₈+8) := by
  constructor
  · simp only [numberTree,p₁.1,p₂.1,p₃.1,p₄.1,p₅.1,p₆.1,p₇.1,p₈.1]
  simp only [numberTree,List.length_append,p₁.2,p₂.2,p₃.2,p₄.2,p₅.2,p₆.2,p₇.2,p₈.2]
  rfl

end FastLDMI.Steps
