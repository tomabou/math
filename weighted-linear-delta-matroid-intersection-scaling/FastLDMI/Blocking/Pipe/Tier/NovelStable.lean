import FastLDMI.Blocking.Pipe.Tier.NovelMailbox

/-! If no native identifier is lost, the first local scan uses an already listed representative. -/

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


namespace Novel
variable {O P₀ Z₀ : Finset X} {w₀ w₁ : ℕ}

variable {r : Reader I X}

variable {b₀ b₁ b₂ : Memo X I K}
    {s₀ s₁ s₂ s₃ : Tape X I K (Journal X Y I K)}
    {ok : Journal X Y I K → Prop}
    {p₀ p₁ p₂ : Notice X I K (Journal X Y I K)}
    {b : Receiver X I K (Journal X Y I K)}
    {a a' : Arrival X I K (Journal X Y I K)}
    {ys zs : List (Arrival X I K (Journal X Y I K))}
omit [Fintype I]

theorem leader_exists
    (w : Deck.Sound A S L δ b₀) (h : i ∈ δ.H)
    (m : δ.marked = insert δ.anchor Z)
    (z : δ.scan b₀ x = some i)
    (a : Persists b₀ b₁)
    (q : Persists (δ.resume i b₀ b₁) b₂)
    (n : δ.proxy b₀ i = none →
      b₂.key δ.anchor ≠ b₂.key (δ.ord (δ.root i))) :
    ∃ e ∈ Z, δ.proxy b₀ i = some e := by
  obtain ⟨d,g,y⟩ := w.choice h
  cases t : δ.proxy b₀ i with
  | none =>
    have r : δ.which b₀ i = δ.ord (δ.root i) := by
      change (δ.proxy b₀ i).getD _ = _
      rw [t];rfl
    exfalso
    apply n t
    rw [←r]
    exact (q.group _ (a.sub d.1) _ (a.sub w.ready.1) joined_key).symm
  | some e =>
    rw [t] at y
    have v : δ.which b₀ i = e := by
      change (δ.proxy b₀ i).getD _ = _
      rw [t];rfl
    rw [v] at g
    have u : e ∈ insert δ.anchor Z := m ▸ y.1
    exact ⟨_,(mem_insert.mp u).resolve_left (fun f => (Deck.scan_some z).2.2.1
      (g.trans (congrArg b₀.key f))),rfl⟩

theorem no_release
    (u : Ready A S L c ok s₀)
    (v : Stage s₀ s₁ n₀) (l : O ⊆ s₀.book.used)
    (h : (c.available s₀ O).card ≤ (c.available s₁ O).card) :
    c.available s₀ O ⊆ c.available s₁ O :=
  subset_of_eq (Finset.eq_of_subset_of_card_le (v.available u l) h).symm

end Novel
end Memo
end
end FastLDMI.Blocking.Route.Pipe

