import FastLDMI.Execution.Steps.Events

/-! A scan state stores seven array handles and one natural number. -/

namespace FastLDMI.Steps.Evaluation
open Scan Star
variable {V K : Type}

def snapshot (a : Evaluation (V → V)) (b : Evaluation (V → Kind)) (c : Evaluation (V → ℕ))
    (d : Evaluation (V → V)) (e : Evaluation (V → K)) (f : Evaluation (V → Bool))
    (g : Evaluation (V → Option V)) (h : Evaluation ℕ) : Evaluation (State V K) :=
  ⟨⟨a.value,b.value,c.value,d.value,e.value,f.value,g.value,h.value⟩,
    a.events ++ b.events ++ c.events ++ d.events ++ e.events ++ f.events ++ g.events ++
      h.events ++ [.store,.store,.store,.store,.store,.store,.store,.store]⟩

theorem snapshot_exact {a : Evaluation (V → V)} {b : Evaluation (V → Kind)}
    {c : Evaluation (V → ℕ)} {d : Evaluation (V → V)} {e : Evaluation (V → K)}
    {f : Evaluation (V → Bool)} {g : Evaluation (V → Option V)} {h : Evaluation ℕ}
    {u v : V → V} {k : V → Kind} {n : V → ℕ} {r : V → K} {s : V → Bool}
    {o : V → Option V} {t j₁ j₂ j₃ j₄ j₅ j₆ j₇ j₈ : ℕ}
    (p₁ : a.Emits u j₁) (p₂ : b.Emits k j₂) (p₃ : c.Emits n j₃) (p₄ : d.Emits v j₄)
    (p₅ : e.Emits r j₅) (p₆ : f.Emits s j₆) (p₇ : g.Emits o j₇) (p₈ : h.Emits t j₈) :
    (snapshot a b c d e f g h).Emits ⟨u,k,n,v,r,s,o,t⟩ (j₁+j₂+j₃+j₄+j₅+j₆+j₇+j₈+8) := by
  constructor
  · simp only [snapshot,p₁.1,p₂.1,p₃.1,p₄.1,p₅.1,p₆.1,p₇.1,p₈.1]
  simp only [snapshot,List.length_append,p₁.2,p₂.2,p₃.2,p₄.2,p₅.2,p₆.2,p₇.2,p₈.2]
  rfl

end FastLDMI.Steps.Evaluation
