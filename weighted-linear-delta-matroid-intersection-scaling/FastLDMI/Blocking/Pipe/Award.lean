import FastLDMI.Blocking.Pipe.ColorCount

/-! Expanding only the winning terminal plan. The number of fetched path columns is bounded by its final support size. -/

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

def Award (A : I → I → K) (S L : Finset I) (out : Ending D₀ d)
    (h : Hit D₀ I K) (P : Finset I) (n : ℕ) :=
  out.winner = some h ∧
    Decode A S (fiber (L \ S) (Pipe.finish (L \ S) h.plan out.colors)) h.plan ∅ P n

theorem VerifiedPeriod.award (h : Guide A S L)
    (v : VerifiedPeriod A S L φ out) (q : out.winner = some hit) :
    ∃ P n, Award A S L out hit P n := by
  obtain ⟨P,n,_,k,_⟩ := (v.won hit q).solution h v.final
  exact ⟨P,n,q,k⟩

theorem Award.unique (o : Tri A) {hit' : Hit D₀ I K}
    (p : Award A S L out hit P n₀) (q : Award A S L out hit' Q n₁) :
    hit = hit' ∧ P = Q ∧ n₀ = n₁ := by
  obtain rfl := Option.some.inj (p.1.symm.trans q.1)
  exact ⟨rfl,p.2.unique o q.2⟩

theorem Award.result (h : Guide A S L)
    (v : VerifiedPeriod A S L φ out) (p : Award A S L out hit P n₀) :
    n₀ ≤ P.card ∧ Prize A S L hit.request.x hit.request.y P out.spent := by
  obtain ⟨Q,n,f,u,k⟩ := (v.won _ p.1).solution h v.final
  obtain ⟨rfl,rfl⟩ := p.2.unique h.upper u
  rw [Ending.spent,p.1]
  exact ⟨f,k⟩

theorem Award.gone (h : Guide A S L)
    (v : VerifiedPeriod A S L φ out) (p : Award A S L out hit P n₀)
    (z : Dual A S P hit.request.x hit.request.y D) (t : Evolve A B D S L P T R) :
    out.spent ∩ (L \ S) ⊆ (L \ S) \ (R \ T) := by
  intro i m
  obtain ⟨x,g⟩ := mem_inter.mp m
  exact mem_sdiff.mpr ⟨g,fun b => (p.result h v).2.dead _ z _ x
    (t.lives _ (mem_sdiff.mp b).1 (mem_sdiff.mp g).1)⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
