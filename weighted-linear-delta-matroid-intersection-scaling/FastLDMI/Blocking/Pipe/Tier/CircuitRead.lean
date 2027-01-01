import FastLDMI.Blocking.Pipe.Tier.CircuitFight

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

inductive Turn (I X K : Type)
  | skip (j : Packet I X K)
  | play (j : Packet I X K) (d : Fight I X K)

namespace Turn
def strokes : Turn I X K → List (Stroke I X K)
  | .skip j => [.issue j false]
  | .play j d => .issue j true :: d.strokes

def answers : Turn I X K → List (Ack I K)
  | .skip _ => []
  | .play _ d => d.answers

def valid : Turn I X K → Prop
  | .skip _ => True
  | .play _ d => d.valid

theorem parse {p q : Turn I X K} (h : p.valid) (g : q.valid)
    (e : p.strokes ++ st₁ = q.strokes ++ st₂)
    (f : p.answers ++ out₁ = q.answers ++ out₂) :
    p = q ∧ st₁ = st₂ ∧ out₁ = out₂ := by
  cases p <;> cases q <;> simp [strokes,answers] at e f
  · obtain ⟨rfl,rfl⟩ := e
    exact ⟨rfl,rfl,f⟩
  obtain ⟨rfl,e⟩ := e
  obtain ⟨rfl,t,k⟩ := Fight.parse h g e f
  exact ⟨rfl,t,k⟩
end Turn

structure Read (st : List (Stroke I X K)) (out : List (Ack I K))
    (ps : List (Turn I X K)) : Prop where
  valid : ∀ p ∈ ps, Turn.valid p
  strokes : ps.flatMap Turn.strokes = st
  answers : ps.flatMap Turn.answers = out

namespace Read
variable {ps qs : List (Turn I X K)} {p' : Turn I X K}

theorem nil : Read (I:=I) (X:=X) (K:=K) [] [] [] :=
  ⟨by simp,rfl,rfl⟩

theorem cons (h : Read st out₀ ps) (v : p'.valid) :
    Read (p'.strokes ++ st) (p'.answers ++ out₀) (p'::ps) := by
  exact ⟨List.forall_mem_cons.mpr ⟨v,h.valid⟩,by rw [List.flatMap_cons,h.strokes],
    by rw [List.flatMap_cons,h.answers]⟩

theorem unique (h : Read st out₀ ps) (g : Read st out₀ qs) : ps = qs := by
  induction ps generalizing st out₀ qs with
  | nil =>
    cases qs with
    | nil => rfl
    | cons p t =>
      have e := g.strokes.trans h.strokes.symm
      cases p <;> simp [Turn.strokes] at e
  | cons p u ih =>
    cases qs with
    | nil =>
      have e := h.strokes.trans g.strokes.symm
      cases p <;> simp [Turn.strokes] at e
    | cons q v =>
      obtain ⟨x,y⟩ := List.forall_mem_cons.mp h.valid
      obtain ⟨z,w⟩ := List.forall_mem_cons.mp g.valid
      have e := h.strokes.trans g.strokes.symm
      have f := h.answers.trans g.answers.symm
      rw [List.flatMap_cons,List.flatMap_cons] at e f
      obtain ⟨rfl,e',f'⟩ := Turn.parse x z e f
      rw [ih (qs:=v) ⟨y,e',f'⟩ ⟨w,rfl,rfl⟩]

end Read


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
