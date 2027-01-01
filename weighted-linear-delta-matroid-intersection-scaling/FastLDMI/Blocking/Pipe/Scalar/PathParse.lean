import FastLDMI.Blocking.Pipe.Scalar.PathLog

/-! Uniqueness of parsing, simultaneously for arbitrary trailing tokens and arbitrary trailing replies. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {P Q R J B₁ B₂ : Type} {m n t u : ℕ}
    {f : P → Q} {g : P → R} {h : P → J}

variable {st st₀ st₁ st₂ : List (Stroke I X K)} {out₀ out₁ out₂ : List (Reply I K)}
    {p q : PathLog I X K} {mem : Memo X I K}
    {ord : I → X} {r r' : Reply I K} {π : Plan I K}
theorem PathLog.parse (h : p.valid) (g : q.valid)
    (e : p.strokes ++ st₁ = q.strokes ++ st₂)
    (f : p.answers ++ out₁ = q.answers ++ out₂) :
    p = q ∧ st₁ = st₂ ∧ out₁ = out₂ := by
  induction p generalizing q st₁ st₂ out₁ out₂ with
  | leaf =>
    cases q <;> simp [strokes,answers] at e f ⊢
    tauto
  | cut a i b u ih =>
    cases q with
    | leaf => simp [strokes] at e
    | cut c j d v =>
      simp [strokes] at e
      obtain ⟨⟨rfl,rfl,rfl⟩,eq⟩ := e
      obtain ⟨rfl,d,w⟩ := ih h.1 g.1 eq f
      exact ⟨rfl,d,w⟩
    | resume c j d v w =>
      simp [strokes] at e
      simp only [answers,List.append_assoc] at f
      obtain ⟨rfl,_,_⟩ := ih h.1 g.1 e.2 f
      exact False.elim (Bool.noConfusion (h.2.symm.trans g.2.1))
  | resume a i b u v ih jh =>
    cases q with
    | leaf => simp [strokes] at e
    | cut c j d t =>
      simp [strokes] at e
      simp only [answers,List.append_assoc] at f
      obtain ⟨rfl,_,_⟩ := ih h.1 g.1 e.2 f
      exact False.elim (Bool.noConfusion (g.2.symm.trans h.2.1))
    | resume c j d t w =>
      simp [strokes] at e
      simp only [answers,List.append_assoc] at f
      obtain ⟨⟨rfl,rfl,rfl⟩,eq⟩ := e
      obtain ⟨rfl,x,y⟩ := ih h.1 g.1 eq f
      obtain ⟨rfl,x,y⟩ := jh h.2.2 g.2.2 x y
      exact ⟨rfl,x,y⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
