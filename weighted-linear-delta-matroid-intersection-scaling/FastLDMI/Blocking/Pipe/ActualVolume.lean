import FastLDMI.Blocking.Pipe.Throughput

/-! Runtime counts for a period use the accepted prefix and actual paid positions, independently of global label capacity. -/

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

def Ending.volume (out : Ending D₀ d) (T : Finset I) (φ : I → I) (depth : ℕ) :=
  2 * (invoices T φ out.paid).card + 2 * out.size + depth

theorem Scan.storage (p : Scan o S L stamp d d.first φ bids out)
    (h : 2 * Fintype.card I + 2 * bids.length + depth ≤ cap) :
    out.volume (L \ S) φ depth ≤ cap := by
  have v := p.prefix.2.1
  have u := card_le_univ (invoices (L \ S) φ out.paid)
  unfold Ending.volume
  omega

structure Actual (A : I → I → K) (S L : Finset I) (c : Machine I X)
    (μ : List X) (p : Ports X) (cap : ℕ) (hs : List (Finset I))
    (out : Ending D₀ d) : Prop where
  correct : VerifiedPeriod A S L c.base out
  count : ∃ loads,
    Traversed A S c μ p cap L (invoices (L \ S) c.base out.paid)
      (2 * out.size) hs d out.next out.paid out.winner.isSome loads ∧
    Counted (out.volume (L \ S) c.base hs.length)
      (invoices (L \ S) c.base out.paid) hs loads

theorem Scan.accounted (g : Cascade A S c μ p cap L hs d)
    (h : Guide A S L) (v : Palette A S L c.base)
    (l : Sockets c μ p cap) (s : Stamps μ bids.length stamp)
    (n : 2 * Fintype.card I + 2 * bids.length + hs.length ≤ cap)
    (t : Scan o S L stamp d d.first c.base bids out) :
    Actual A S L c μ p cap hs out := by
  have r := t.feed v l s (by omega)
  have e := t.log.2.1
  have m : Feed A S L (invoices (L \ S) c.base out.paid) c μ
      (out.volume (L \ S) c.base hs.length) (2 * out.size)
        d out.next out.paid out.winner.isSome := by
    refine ⟨r.active,r.paid,r.history,r.contract,r.labels,?_⟩
    unfold serialBudget Ending.volume
    omega
  exact ⟨t.valid g.sound h v,g.throughput m le_rfl (t.storage n)⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
