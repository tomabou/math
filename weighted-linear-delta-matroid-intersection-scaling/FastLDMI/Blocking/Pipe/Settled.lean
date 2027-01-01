import FastLDMI.Blocking.Pipe.Endowment

/-! Every accepted prefix gives pointwise correct replies. Payment, updates and responses are from that same stream. -/

namespace FastLDMI.Blocking.Route.Pipe
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}
variable {B : I → I → K} {u v : I → K}
variable {T H R E V M N : Finset I} {f g p r c d : I → K}

variable {φ ψ : I → I}

variable {J : Finset I} {o : Arms.Dag.Order I}

variable {X : Type} {a₁ a₂ a₃ a₄ : X}
namespace Memo

variable {b₀ b₁ b₂ : Memo X I K}

variable {ord : I → X} {plan : Plan I K} {ans : Option (Plan I K)}

variable [LinearOrder X] {d : Arms.Dag.Order X} {e : X} {Z : Finset X}
    {tag : Option X}

variable {Y : Type} {okay : Y → Prop} {step : Deck.Child X Y I K}
    {y₀ y₁ : Y} {μ ν : List X} {c₀ c₁ c₂ : ℕ}

variable {c : Machine I X} {s₀ s₁ s₂ s₃ : Tape X I K Y}
    {q₀ q₁ : Reply I K} {tr : Lane.Tree I}

variable {p₀ p₁ p₂ : Notice X I K Y}

variable [DecidableEq K] {j₀ j₁ j₂ : Job I X K} {t₀ t₁ t₂ : Lane.Tree I}
variable {q : Argument I X K}

variable {F G E B₀ : Finset X} {m : Y → ℕ} {n₀ n₁ : ℕ}

variable {courier : Courier step} {base : I → I} {δ : Deck I X}

variable {j : Packet I X K} {z₀ z₁ z₂ : X → X}

variable {b : Receiver X I K Y} {a a' : Arrival X I K Y}

variable {qs rs : List (Packet I X K)} {b₁ b₂ : Receiver X I K Y}
    {a₀ a₁ a₂ : Arrival X I K Y}

variable {ys zs : List (Arrival X I K Y)}

def Answered (A : I → I → K) (S L H : Finset I) (j : Packet I X K)
    (a : Arrival X I K Y) :=
  Correct A S L j.x j.y a.paid a.reply ∧ Roof L H j.x j.y a.paid

structure Settled (A : I → I → K) (S L : Finset I) (c : Machine I X)
    (okay : Y → Prop) (b : Receiver X I K Y)
    (qs : List (Packet I X K)) (ys : List (Arrival X I K Y))
    (a : Arrival X I K Y) : Prop where
  endState : Receptive A S L c okay a.final
  stage : Stage b.tape a.final.tape a.scheduled
  right : List.Forall₂ (Answered A S L c.H) qs ys
  paid : a.paid ⊆ L

theorem Stream.settled (g : Deck.Good A S L c.H okay step)
    (u : Receptive A S L c okay b)
    (d : Coherent c S L F b.tape qs)
    (n : Space c (L \ S) n₀ b F) (z : (labels F qs).card ≤ n₀)
    (p : Stream A S L c step b qs ys a) :
    Settled A S L c okay b qs ys a := by
  induction p generalizing F with
  | nil => exact ⟨u,.refl,.nil,empty_subset _⟩
  | win v _ =>
    have h := v.valid g u d.first n.room
    exact ⟨h.state,h.progress,.cons ⟨h.answer,h.roof⟩ .nil,h.roof.1⟩
  | more v e q ih =>
    have h := v.valid g u d.first n.room
    obtain ⟨f,y⟩ := v.shield g u d.first n.room
    have n' := n.transfer u v h e ((card_le_card labels_one).trans z)
    have r := ih h.state (d.next f y) n' z
    exact ⟨r.endState,h.progress.chain r.stage,
      .cons ⟨h.answer,h.roof⟩ r.right,union_subset h.roof.1 r.paid⟩

theorem Stream.paid (p : Stream A S L c step b qs ys a) :
    i ∈ a.paid ↔ ∃ v ∈ ys, i ∈ v.paid := by
  induction p with
  | nil => simp [Receiver.idle]
  | win _ _ => simp
  | more _ _ _ ih =>
    simp only [Arrival.cont,mem_union,ih,List.mem_cons]
    grind

end Memo
end
end FastLDMI.Blocking.Route.Pipe
