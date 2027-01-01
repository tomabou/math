import FastLDMI.Blocking.Pipe.Tier.NovelStable

/-! For a residual with a nonempty initial scan, the first message alone covers the extra name. -/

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
theorem matched_scan
    (w : Deck.Sound A S L δ b₀)
    (v : Deck.Walk δ L (logged sink) b₀ s tag x b₂ t ans R tr) (y : ans = none)
    (m : δ.marked = insert δ.anchor Z)
    (f : r.L = L \ δ.H)
    (z : δ.scan b₀ x ≠ none)
    (h : ∀ i ∈ R, i ∈ δ.H → δ.proxy b₀ i = none →
      b₂.key δ.anchor ≠ b₂.key (δ.ord (δ.root i))) :
    r.amount (insert δ.anchor Z) t.log ≤ r.amount Z s.log := by
  cases v with
  | done n => exact (z n).elim
  | win => contradiction
  | @loss _ b _ _ _ _ u _ i _ _ _ _ _ n d g =>
    have l := (Deck.scan_some n).1
    obtain ⟨a,k,e⟩ := leader_exists w l m n d.persists g.persists
      (h _ (mem_insert_self ..) l)
    have j := w.stored l (by simp [e])
    rw [e] at d
    exact (against g (mem_insert_self ..)).trans
      (tagged d j (w.valid.line (w.choice l).1) k f)

theorem saved_scan
    (w : Ready A S L c ok s₀)
    (v : Deck.Walk (c.deck s₀ e) L (logged sink)
      s₀.book s₀.child tag (s₀.book.val a₁) b₂ t none R tr)
    (m : s₀.listed = insert e Z)
    (f : r.L = L \ c.H)
    (z : (c.deck s₀ e).scan s₀.book (s₀.book.val a₁) ≠ none)
    (a : Required c O R)
    (h : c.available s₀ O ⊆ c.available (s₀.transfer b₂ t) O) :
    r.amount (insert e Z) t.log ≤ r.amount Z s₀.child.log := by
  have l : e ∈ s₀.listed := by rw [m]; exact mem_insert_self ..
  apply matched_scan (w.deck l) v rfl m f z
  intro i j q n
  exact (free_iff.mp (h (mem_filter.mpr ⟨a _ j q,n⟩))).2 _ l

end Novel
end Memo
end
end FastLDMI.Blocking.Route.Pipe

