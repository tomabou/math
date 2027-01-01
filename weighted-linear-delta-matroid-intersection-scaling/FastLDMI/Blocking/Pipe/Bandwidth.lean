import FastLDMI.Blocking.Pipe.Outbound

/-! The stage width increases only by twice the number of native roots in the current row slab and an endpoint allowance of one. -/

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

structure Inflow (c : Machine I X) (A : I → I → K) (S L U : Finset I)
    (n : ℕ) (s : Tape X I K Y) (qs : List (Packet I X K)) : Prop where
  consistent : Coherent c S L (U.image c.ord) s qs
  volume : (labels (U.image c.ord) qs).card ≤ U.card + n + (U ∩ c.H).card

structure StageTotals (c : Machine I X) (A : I → I → K) (S L U : Finset I)
    (n : ℕ) (courier : Courier step) (m : Y → ℕ) (a : Arrival X I K Y) : Prop where
  output : Outbound c.ord A ((L \ S) \ c.H) (U \ c.H)
    (n + 2 * (U ∩ c.H).card + 1) courier m a.final.tape.child
  active : a.active ≤ 2 * U.card + n + 1
  retained : a.retained ≤ 28 * U.card + 14 * n + 6
  dfs : a.visits ≤ 34 * U.card + 17 * n + 6
  calls : courier.calls a.final.tape.child ≤ 62 * U.card + 31 * n + 12

theorem Inflow.budget (d : Inflow c A S L U n₁ s₀ qs) :
    (labels (U.image c.ord) qs).card ≤ 2 * U.card + n₁ := by
  have l : (U ∩ c.H).card ≤ U.card := card_le_card inter_subset_left
  have h := d.volume
  omega

theorem Receipt.net (u : Native c (L \ S) U)
    (d : Inflow c A S L U n₁ (c.launch (L \ S) A y₀ μ).tape qs)
    (q : Quiet courier m y₀)
    (p : Receipt c (L \ S) m courier (c.launch (L \ S) A y₀ μ) (U.image c.ord)
      (labels (U.image c.ord) qs) a) :
    a.final.tape.demand m ≤ ((L \ S) \ c.H).card + (n₁ + 2 * (U ∩ c.H).card + 1) := by
  have o := p.ledger.access.order
  have v := p.names
  have z := u.unlisted (A:=A) (μ:=μ) (y₀:=y₀)
  have h := d.volume
  have l : (c.launch (L \ S) A y₀ μ).tape.demand m = ((L \ S) \ c.H).card := by
    change m y₀ + (((L \ S) \ c.H).image c.ord).card = _
    rw [q.meter,zero_add,card_image_of_injective _ o.injective]
  rw [l,card_image_of_injective _ o.injective] at v
  omega

end Memo
end
end FastLDMI.Blocking.Route.Pipe
