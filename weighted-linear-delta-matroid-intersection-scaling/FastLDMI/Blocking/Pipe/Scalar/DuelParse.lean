import FastLDMI.Blocking.Pipe.Scalar.DuelLog

/-! At a split the result of the first parse decides whether to request another subtree. -/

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
variable {d₁ d₂ d₃ : DuelLog I X K} {u v : Sides I} {z : FlatLog I X K}
    {loan : Option (X × X)} {split : ForkData I X K}
theorem DuelLog.parse (h : d₁.valid) (g : d₂.valid)
    (e : d₁.strokes ++ st₁ = d₂.strokes ++ st₂)
    (f : d₁.answers ++ out₁ = d₂.answers ++ out₂) :
    d₁ = d₂ ∧ st₁ = st₂ ∧ out₁ = out₂ := by
  induction d₁ generalizing d₂ st₁ st₂ out₁ out₂ with
  | same | empty =>
    cases d₂ <;> simp [strokes,answers] at e f ⊢
    tauto
  | proxy =>
    cases d₂ <;> simp [strokes] at e
    obtain ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,eq⟩ := e
    obtain ⟨rfl,u,v⟩ := PathLog.parse h g eq f
    exact ⟨rfl,u,v⟩
  | flat =>
    cases d₂ <;> simp [strokes] at e
    obtain ⟨⟨rfl,rfl⟩,rfl,eq⟩ := e
    obtain ⟨rfl,u,v⟩ := FlatLog.parse h g eq f
    exact ⟨rfl,u,v⟩
  | early _ _ _ d ih =>
    cases d₂ <;> simp [strokes] at e <;> simp only [answers,List.append_assoc] at f
    · obtain ⟨⟨rfl,rfl⟩,rfl,eq⟩ := e
      obtain ⟨rfl,u,v⟩ := ih h.1 g.1 eq f
      exact ⟨rfl,u,v⟩
    obtain ⟨rfl,_,_⟩ := ih h.1 g.1 e.2.2 f
    exact False.elim (Bool.noConfusion (h.2.symm.trans g.2.1))
  | again _ _ _ d n ih jh =>
    cases d₂ <;> simp [strokes] at e <;> simp only [answers,List.append_assoc] at f
    · obtain ⟨rfl,_,_⟩ := ih h.1 g.1 e.2.2 f
      exact False.elim (Bool.noConfusion (g.2.symm.trans h.2.1))
    obtain ⟨⟨rfl,rfl⟩,rfl,eq⟩ := e
    obtain ⟨rfl,x,y⟩ := ih h.1 g.1 eq f
    obtain ⟨rfl,u,v⟩ := jh h.2.2 g.2.2 x y
    exact ⟨rfl,u,v⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
