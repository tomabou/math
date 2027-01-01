import FastLDMI.Blocking.Pipe.Bandwidth

/-! A period-local estimate for a complete charged stage, after the input references and actual winning path are known. -/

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

theorem Receipt.totals (u : Native c (L \ S) U)
    (d : Inflow c A S L U n₁ (c.launch (L \ S) A y₀ μ).tape qs)
    (q : Quiet courier m y₀)
    (p : Receipt c (L \ S) m courier (c.launch (L \ S) A y₀ μ) (U.image c.ord)
      (labels (U.image c.ord) qs) a)
    (v : Ready A S L c okay a.final.tape) :
    StageTotals c A S L U n₁ courier m a := by
  have z := d.budget
  refine ⟨stage_outbound p.ledger.access.order d.consistent v p.ledger.legal (p.net u d q),
    ?_,?_,?_,?_⟩
  · have l := p.active
    omega
  · have l := p.cuts
    omega
  · have l := p.dfs
    omega
  have l := p.calls
  simp only [Machine.launch,q.calls] at l
  omega

theorem Stream.stage_bound (g : Deck.Good A S L c.H okay step)
    (meter : Deck.Meters step okay m) (q : Quiet courier m y₀) (v : okay y₀)
    (l : Seeded A S L c n₀ μ)
    (u : Native c (L \ S) U)
    (d : Inflow c A S L U n₁ (c.launch (L \ S) A y₀ μ).tape qs)
    (z : 2 * U.card + n₁ ≤ n₀)
    (p : Stream A S L c step (c.launch (L \ S) A y₀ μ) qs ys a)
    (r : Required c (U.image c.ord) a.paid) :
    StageTotals c A S L U n₁ courier m a := by
  have z₀ := d.budget.trans z
  have n := l.ready ((card_le_card labels_mono).trans z₀) (A:=A) (y₀:=y₀)
  have h := p.settled g (l.start v) d.consistent n z₀
  have w := p.charge g meter (l.start v) (l.traced u q) d.consistent n z₀ r
  exact (w.receipt labels_mono).totals u d q h.endState.ready

end Memo
end
end FastLDMI.Blocking.Route.Pipe
