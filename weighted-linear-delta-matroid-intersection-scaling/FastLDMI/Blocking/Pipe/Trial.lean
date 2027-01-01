import FastLDMI.Blocking.Pipe.Invoices

/-! A terminal comparison issues a fresh right tag and an anonymous left request. Zero right anchors are settled locally. -/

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

structure Bid (D I K : Type) where
  token : D
  x : I → K
  y : I → K

inductive Trial (o : Arms.Dag.Order I) (L : Finset I) (stamp : ℕ → X)
    (d : Link X I K) (s : d.Queue) (b : Bid D₀ I K) :
    d.Queue → Reply I K → Finset I → Prop where
  | dark : spot o L b.y = none → Trial o L stamp d s b s (.loss ∅) ∅
  | send {u q R} : spot o L b.y ≠ none →
      d.child s none (stamp s.serial) b.x b.y u q R →
      Trial o L stamp d s b u q R

variable {bid : Bid D₀ I K}

theorem trial (g : SoundSink A S L d.sink)
    (o : Arms.Dag.Order I) (stamp : ℕ → X) (s : d.Queue) (b : Bid D₀ I K) :
    ∃ u q R, Trial o L stamp d s b u q R := by
  by_cases v : spot o L b.y = none
  · exact ⟨_,_,_,.dark v⟩
  let m : Mail X I K := ⟨s.serial,none,stamp s.serial,b.x,b.y⟩
  obtain ⟨w,r,R,h⟩ := g.total s.state m (spot_lit v)
  exact ⟨⟨w,s.log ++ [m]⟩,_,_,.send v ⟨rfl,h⟩⟩

theorem Trial.unique (g : SoundSink A S L d.sink)
    (t : Trial o L stamp d v₀ bid v₁ q₀ R)
    (k : Trial o L stamp d v₀ bid v₂ q₁ W) :
    v₁ = v₂ ∧ q₀ = q₁ ∧ R = W := by
  cases t with
  | dark =>
    cases k with
    | dark => exact ⟨rfl,rfl,rfl⟩
    | send => contradiction
  | send _ v =>
    cases k with
    | dark => contradiction
    | send _ w => exact g.unique.logged _ _ _ _ _ _ _ _ _ _ _ v w

theorem Trial.events (t : Trial o L stamp d v₀ bid v₁ q₀ R) :
    Trail d.child v₀ v₁ R (wins q₀) := by
  cases t with
  | dark => exact .stay
  | send _ v => exact .one v

end Memo
end
end FastLDMI.Blocking.Route.Pipe
