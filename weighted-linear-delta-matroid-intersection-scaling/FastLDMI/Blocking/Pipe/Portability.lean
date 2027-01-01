import FastLDMI.Blocking.Pipe.StageBound

/-! Only the public ordinary range and the current spare bank are transmitted. The receiver can reuse the same finite register axis. -/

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

def Portable (ord : I → X) (T : Finset I) (μ : List X)
    (courier : Courier step) (s : Y) : Prop :=
  ∀ e x, courier.seen s e x → e ∈ T.image ord ∨ e ∈ μ

def Confined (s t : Tape X I K Y) :=
  ∀ e ∉ s.spare, e ∉ t.spare ∧ (e ∈ t.listed → e ∈ s.listed)

theorem Confined.receive (p : Shield (j.start s₀) s₁) : Confined s₀ s₁ := by
  intro e n
  obtain ⟨t,_,q⟩ := p _ (by rw [Packet.static.2.2];exact n)
  rw [Packet.static.2.1] at q
  exact ⟨t,q⟩

theorem Confined.chain (p : Confined s₀ s₁) (q : Confined s₁ s₂) :
    Confined s₀ s₂ := by
  intro e n
  obtain ⟨m,t⟩ := p _ n
  obtain ⟨v,r⟩ := q _ m
  exact ⟨v,t ∘ r⟩

theorem Stream.confined (g : Deck.Good A S L c.H okay step)
    (u : Receptive A S L c okay b)
    (d : Coherent c S L F b.tape qs)
    (n : Space c (L \ S) n₀ b F) (z : (labels F qs).card ≤ n₀)
    (p : Stream A S L c step b qs ys a) : Confined b.tape a.final.tape := by
  induction p generalizing F with
  | nil => exact fun _ v => ⟨v,id⟩
  | win v _ => exact .receive (v.shield g u d.first n.room).1
  | more v e q ih =>
    have h := v.valid g u d.first n.room
    obtain ⟨f,y⟩ := v.shield g u d.first n.room
    have n' := n.transfer u v h e ((card_le_card labels_one).trans z)
    exact Confined.chain (.receive f) (ih h.state (d.next f y) n' z)

end Memo
end
end FastLDMI.Blocking.Route.Pipe
