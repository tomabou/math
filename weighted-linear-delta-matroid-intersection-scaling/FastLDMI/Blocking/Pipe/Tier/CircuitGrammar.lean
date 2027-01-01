import FastLDMI.Blocking.Pipe.Tier.CircuitAdmit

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

def Ack.won : Ack I K → Bool
  | .loss _ => false
  | .win _ => true

inductive Hop (I X K : Type)
  | leaf (e : X) (r : Ack I K)
  | cut (e : X) (i : I) (a : X) (child : Hop I X K)
  | resume (e : X) (i : I) (a : X) (child next : Hop I X K)

namespace Hop

def strokes : Hop I X K → List (Stroke I X K)
  | .leaf e _ => [.descend e none]
  | .cut e i a d => .descend e (some (i,a)) :: d.strokes
  | .resume e i a d n => .descend e (some (i,a)) :: (d.strokes ++ n.strokes)

def answers : Hop I X K → List (Ack I K)
  | .leaf _ r => [r]
  | .cut _ _ _ d => d.answers
  | .resume _ _ _ d n => d.answers ++ n.answers

def won : Hop I X K → Bool
  | .leaf _ r => Ack.won r
  | .cut .. => true
  | .resume _ _ _ _ n => n.won

def valid : Hop I X K → Prop
  | .leaf .. => True
  | .cut _ _ _ d => d.valid ∧ d.won = true
  | .resume _ _ _ d n => d.valid ∧ d.won = false ∧ n.valid

end Hop


theorem Hop.parse {p q : Hop I X K} (h : p.valid) (g : q.valid)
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

inductive Plain (I X K : Type)
  | stop (a b : X)
  | lift (a b e : X) (x : I → K) (zero : Bool) (d : Hop I X K)

namespace Plain
def strokes : Plain I X K → List (Stroke I X K)
  | .stop a b => [.flat a b none]
  | .lift a b e x z d => .flat a b (some (e,x,z)) :: d.strokes

def answers : Plain I X K → List (Ack I K)
  | .stop .. => []
  | .lift _ _ _ _ _ d => d.answers

def valid : Plain I X K → Prop
  | .stop .. => True
  | .lift _ _ _ _ _ d => d.valid

def won : Plain I X K → Bool
  | .stop .. => false
  | .lift _ _ _ _ _ d => d.won

theorem parse {p q : Plain I X K} (h : p.valid) (g : q.valid)
    (e : p.strokes ++ st₁ = q.strokes ++ st₂)
    (f : p.answers ++ out₁ = q.answers ++ out₂) :
    p = q ∧ st₁ = st₂ ∧ out₁ = out₂ := by
  cases p <;> cases q <;> simp [strokes,answers] at e f ⊢
  · tauto
  obtain ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,w⟩ := e
  obtain ⟨rfl,u,v⟩ := Hop.parse h g w f
  exact by simp [u,v]
end Plain


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
