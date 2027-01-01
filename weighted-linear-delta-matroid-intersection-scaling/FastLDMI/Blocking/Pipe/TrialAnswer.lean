import FastLDMI.Blocking.Pipe.Trial

/-! Rejection precludes every support, and the resulting merge is valid. Acceptance records the charged reconstruction plan. -/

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

variable {ms ns : List (Mail X I K)} {idx : Y → ℕ} {win : Bool} {y₂ : Y}
    {letter : Mail X I K}

variable {sink : Sink X Y I K} {s t t' : Journal X Y I K}

variable {p : Ports X} {budget : ℕ} {a₁ a₂ : X}

variable {service : Sink X (Receiver X I K Y) I K}
    {a₀ a₁ a₂ : Arrival X I K Y}
    {src dst : Journal X (Receiver X I K Y) I K}

variable {d u : Link X I K} {cap width depth : ℕ}
    {endq : d.Queue} {hs : List (Finset I)}

variable {D₀ : Type} {stamp : ℕ → X} {v₀ v₁ v₂ : d.Queue}

variable {bid : Bid D₀ I K} {bids failed pending : List (Bid D₀ I K)}

theorem over_empty : over T φ ∅ = φ := by
  funext i
  simp [over,repaint,cluster]

theorem Trial.loss (g : SoundSink A S L d.sink)
    (h : Guide A S L) (a : Palette A S L φ)
    (t : Trial o L stamp d v₀ bid v₁ (.loss W) R) :
    Closed A S L bid.x bid.y ∧ R ⊆ W ∧ W ⊆ L \ S ∧
      Palette A S L (over (L \ S) φ W) := by
  cases t with
  | dark q =>
    rw [over_empty]
    refine ⟨Closed.swap (Closed.dark h.upper ?_),Subset.rfl,empty_subset _,a⟩
    rintro ⟨i,m,w⟩
    exact w (spot_none.mp q _ m)
  | send _ k =>
    have v : Correct A S L bid.x bid.y R (.loss W) :=
      (g.returns _ _ _ _ _ k.2).2.1
    refine ⟨v.2.closed h,v.1,v.2.cover,?_⟩
    obtain ⟨_,_,r,_⟩ := v
    exact a.merge h r

theorem Trial.prize (g : SoundSink A S L d.sink)
    (t : Trial o L stamp d v₀ bid v₁ (.win plan) R) :
    Won A S L bid.x bid.y R plan := by
  cases t with
  | send _ k => exact (g.returns _ _ _ _ _ k.2).2.1

def Branded (stamp : ℕ → X) (s : Journal X Y I K) :=
  ∀ m ∈ s.log, m.tag = none ∧ m.anchor = stamp m.number

theorem Trial.mark (t : Trial o L stamp d v₀ bid v₁ q₀ R) (z : Branded stamp v₀) :
    Branded stamp v₁ ∧ v₁.serial ≤ v₀.serial + 1 := by
  cases t with
  | dark => exact ⟨z,Nat.le_succ _⟩
  | send _ k =>
    refine ⟨?_,by simp [Journal.serial,k.1]⟩
    intro m h
    rw [k.1,List.mem_append,List.mem_singleton] at h
    rcases h with y|rfl
    · exact z _ y
    exact ⟨rfl,rfl⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
