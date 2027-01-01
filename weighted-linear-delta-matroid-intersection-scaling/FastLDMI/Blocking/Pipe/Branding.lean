import FastLDMI.Blocking.Pipe.PeriodValid

/-! Top-level terminal labels are distinct. Their number grows with the consumed prefix only. -/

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

structure Stamps (μ : List X) (length : ℕ) (stamp : ℕ → X) : Prop where
  fresh : ∀ i < length, stamp i ∈ μ
  single : ∀ i < length, ∀ j < length, stamp i = stamp j → i = j

theorem Scan.written (p : Scan o S L stamp d v₀ φ bids out)
    (z : Branded stamp v₀) :
    Branded stamp out.next ∧ out.next.serial ≤ v₀.serial + out.size := by
  induction p with
  | stop => exact ⟨z,le_rfl⟩
  | success t => exact t.mark z
  | pass t _ ih =>
    obtain ⟨u,q⟩ := t.mark z
    obtain ⟨r,v⟩ := ih u
    refine ⟨r,?_⟩
    simp only [Ending.size,Ending.prepend,List.length_cons] at v ⊢
    omega

theorem Scan.log (p : Scan o S L stamp d d.first φ bids out) :
    Branded stamp out.next ∧ out.next.serial ≤ out.size ∧
      Numbered out.next.log 0 out.next.serial := by
  have z : Branded stamp d.first := by intro m h;contradiction
  obtain ⟨r,v⟩ := p.written z
  obtain ⟨ms,t⟩ := p.history.transcript Journal.serial
  have e : out.next.log = ms := t.log
  subst ms
  exact ⟨r,by simpa only [Link.first,Journal.serial,List.length_nil,zero_add] using v,t.indexed⟩

theorem Branded.lookup (z : Branded stamp s) (v : s.seen e x) :
    ∃ j ∈ s.log, e = stamp j.number ∧ x = j.y := by
  obtain ⟨j,h,m⟩ := v
  obtain ⟨f,g⟩ := z _ h
  rcases m with ⟨rfl,rfl⟩|⟨t,_⟩
  · exact ⟨_,h,g,rfl⟩
  rw [f] at t
  contradiction

end Memo
end
end FastLDMI.Blocking.Route.Pipe
