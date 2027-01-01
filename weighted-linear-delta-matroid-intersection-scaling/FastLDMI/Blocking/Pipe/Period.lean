import FastLDMI.Blocking.Pipe.TrialAnswer

/-! Root terminal pairs are consumed until the first accepted pair or exhaustion. Retained masks and the final plan come from these very same calls. -/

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

structure Hit (D I K : Type) where
  request : Bid D I K
  plan : Plan I K
  paid : Finset I

structure Ending (D : Type) (d : Link X I K) where
  next : d.Queue
  failed : List (Bid D I K)
  winner : Option (Hit D I K)
  unused : List (Bid D I K)
  colors : I → I
  paid : Finset I

def Ending.empty (D : Type) (d : Link X I K) (s : d.Queue) (φ : I → I) : Ending D d :=
  ⟨s,[],none,[],φ,∅⟩

def Ending.found (s : d.Queue) (φ : I → I) (q : Bid D₀ I K)
    (plan : Plan I K) (R : Finset I) (rest : List (Bid D₀ I K)) : Ending D₀ d :=
  ⟨s,[],some ⟨q,plan,R⟩,rest,φ,R⟩

def Ending.prepend (q : Bid D₀ I K) (R : Finset I) (t : Ending D₀ d) : Ending D₀ d :=
  {t with failed := q :: t.failed, paid := R ∪ t.paid}

def Ending.size (t : Ending D₀ d) := t.failed.length + t.winner.toList.length

def Ending.spent (t : Ending D₀ d) : Finset I :=
  (t.winner.map Hit.paid).getD ∅

def Ending.ordered (t : Ending D₀ d) :=
  t.failed ++ t.winner.toList.map Hit.request ++ t.unused

inductive Scan (o : Arms.Dag.Order I) (S L : Finset I)
    (stamp : ℕ → X) (d : Link X I K) :
    d.Queue → (I → I) → List (Bid D₀ I K) → Ending D₀ d → Prop where
  | stop {s φ} : Scan o S L stamp d s φ [] (.empty _ _ s φ)
  | success {s φ q qs v plan R} :
      Trial o L stamp d s q v (.win plan) R →
      Scan o S L stamp d s φ (q :: qs) (.found v φ q plan R qs)
  | pass {s φ q qs v W R t} :
      Trial o L stamp d s q v (.loss W) R →
      Scan o S L stamp d v (over (L \ S) φ W) qs t →
      Scan o S L stamp d s φ (q :: qs) (t.prepend q R)

end Memo
end
end FastLDMI.Blocking.Route.Pipe
