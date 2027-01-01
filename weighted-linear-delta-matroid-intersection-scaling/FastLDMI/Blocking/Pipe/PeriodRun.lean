import FastLDMI.Blocking.Pipe.Period

/-! Existence, uniqueness, consumed prefix and child provenance of the root period. -/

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

variable {out out' : Ending D₀ d} {hit : Hit D₀ I K}

theorem scan (g : SoundSink A S L d.sink)
    (o : Arms.Dag.Order I) (stamp : ℕ → X) (s : d.Queue) (φ : I → I)
    (bids : List (Bid D₀ I K)) : ∃ out, Scan o S L stamp d s φ bids out := by
  induction bids generalizing s φ with
  | nil => exact ⟨_,.stop⟩
  | cons b bs ih =>
    obtain ⟨u,q,R,t⟩ := trial g o stamp s b
    cases q with
    | win => exact ⟨_,.success t⟩
    | loss W =>
      obtain ⟨r,v⟩ := ih u (over (L \ S) φ W)
      exact ⟨_,.pass t v⟩

theorem Scan.unique (g : SoundSink A S L d.sink)
    (p : Scan o S L stamp d v₀ φ bids out)
    (q : Scan o S L stamp d v₀ φ bids out') : out = out' := by
  induction p generalizing out' with
  | stop => cases q;rfl
  | success v =>
    cases q with
    | success w =>
      obtain ⟨rfl,h,rfl⟩ := v.unique g w
      cases h;rfl
    | pass w => cases (v.unique g w).2.1
  | pass v _ ih =>
    cases q with
    | success w => cases (v.unique g w).2.1
    | pass w z =>
      obtain ⟨rfl,h,rfl⟩ := v.unique g w
      cases h
      rw [ih z]

theorem Scan.prefix (p : Scan o S L stamp d v₀ φ bids out) :
    out.ordered = bids ∧ out.size + out.unused.length = bids.length ∧
      (out.winner = none → out.unused = []) := by
  induction p with
  | stop => exact ⟨rfl,rfl,fun _ => rfl⟩
  | success => exact ⟨rfl,by simp [Ending.found,Ending.size,add_comm],fun h => by contradiction⟩
  | pass v _ ih =>
    obtain ⟨l,h,r⟩ := ih
    refine ⟨congrArg (List.cons _) l,?_,r⟩
    simp only [Ending.size,Ending.prepend,List.length_cons] at h ⊢
    omega

theorem Scan.history (p : Scan o S L stamp d v₀ φ bids out) :
    Trail d.child v₀ out.next out.paid out.winner.isSome := by
  induction p with
  | stop => exact .stay
  | success v => exact v.events
  | pass v _ ih => exact .more v.events ih

end Memo
end
end FastLDMI.Blocking.Route.Pipe
