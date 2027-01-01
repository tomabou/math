import FastLDMI.Blocking.Pipe.Tier.CircuitGrammar

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
set_option synthInstance.maxSize 1800

variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V W : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ χ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v l r : ℕ}

variable {p p' p'' : Pad I} {R R' R'' : Frame I}

variable {q : Room d} {s : Table q I K} {b₀ b₁ : Memo X I K}
    {Y G : Type} {P : Pad I → Y → Prop} {Q : Pad I → G → Prop}
    {z : Result (Table q I K × Y)}

variable [Fintype X]

variable {st st₁ st₂ : List (Stroke I X K)} {out₀ out₁ out₂ : List (Ack I K)}

inductive Fight (I X K : Type)
  | same (a b : X)
  | proxy (a b u v i j : X) (d : Hop I X K)
  | empty (a b : X)
  | flat (a b : X) (w : Option (X × (I → K))) (z : Plain I X K)
  | early (a b : X) (f : ForkData I X K) (d : Fight I X K)
  | again (a b : X) (f : ForkData I X K) (d n : Fight I X K)

namespace Fight

def strokes : Fight I X K → List (Stroke I X K)
  | .same a b => [.beginAt a b .same]
  | .proxy a b u v i j d => .beginAt a b (.proxy u v i j) :: d.strokes
  | .empty a b => [.beginAt a b .clear,.empty]
  | .flat a b w z => .beginAt a b .clear :: .wipe w :: z.strokes
  | .early a b f d => .beginAt a b .clear :: .split f :: d.strokes
  | .again a b f d n => .beginAt a b .clear :: .split f :: (d.strokes ++ n.strokes)

def answers : Fight I X K → List (Ack I K)
  | .same .. | .empty .. => []
  | .proxy _ _ _ _ _ _ d => d.answers
  | .flat _ _ _ z => z.answers
  | .early _ _ _ d => d.answers
  | .again _ _ _ d n => d.answers ++ n.answers

def won : Fight I X K → Bool
  | .same .. | .empty .. => false
  | .proxy _ _ _ _ _ _ d => d.won
  | .flat _ _ _ z => z.won
  | .early .. => true
  | .again _ _ _ _ n => n.won

def valid : Fight I X K → Prop
  | .same .. | .empty .. => True
  | .proxy _ _ _ _ _ _ d => d.valid
  | .flat _ _ _ z => z.valid
  | .early _ _ _ d => d.valid ∧ d.won = true
  | .again _ _ _ d n => d.valid ∧ d.won = false ∧ n.valid

end Fight

theorem Fight.parse {d₁ d₂ : Fight I X K} (h : d₁.valid) (g : d₂.valid)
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
    obtain ⟨rfl,u,v⟩ := Hop.parse h g eq f
    exact ⟨rfl,u,v⟩
  | flat =>
    cases d₂ <;> simp [strokes] at e
    obtain ⟨⟨rfl,rfl⟩,rfl,eq⟩ := e
    obtain ⟨rfl,u,v⟩ := Plain.parse h g eq f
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
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
