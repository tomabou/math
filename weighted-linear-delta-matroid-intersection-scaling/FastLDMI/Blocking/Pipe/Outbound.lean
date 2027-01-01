import FastLDMI.Blocking.Pipe.Settled

/-! The lower service sees only eligible ordinary rows and a bounded number of other labels. -/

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

def Outbound (ord : I → X) (A : I → I → K) (T U : Finset I) (n : ℕ)
    (courier : Courier step) (m : Y → ℕ) (s : Y) : Prop :=
  ∃ Z : Finset X, m s + Z.card ≤ n ∧ Disjoint Z (T.image ord) ∧
    (∀ e x, courier.seen s e x →
      e ∈ Z ∨ ∃ i ∈ U, ord i = e ∧ A i = x) ∧
    ∀ e x y, courier.seen s e x → courier.seen s e y → x = y

theorem Coherent.protect (d : Coherent c S L F s₀ qs)
    (v : i ∈ L \ S) (e : c.ord i ∈ labels F qs) : c.ord i ∈ F := by
  rcases labels_iff.mp e with m | ⟨x,m⟩
  · exact m
  exact (d.allow _ _ m).resolve_right fun h => h _ v rfl

theorem stage_outbound (o : StrictAnti c.ord)
    (d : Coherent c S L (U.image c.ord) s₀ qs)
    (u : Ready A S L c okay s₁)
    (w : Reportable c (L \ S) (labels (U.image c.ord) qs) s₁ courier)
    (h : s₁.demand m ≤ ((L \ S) \ c.H).card + n₁) :
    Outbound c.ord A ((L \ S) \ c.H) (U \ c.H) n₁ courier m s₁.child := by
  let T := (L \ S) \ c.H
  have z : T.image c.ord ⊆ s₁.listed := by
    intro e v
    obtain ⟨i,k,rfl⟩ := mem_image.mp v
    exact u.shared _ k
  refine ⟨s₁.listed \ T.image c.ord,?_,sdiff_disjoint,?_,?_⟩
  · have g := card_sdiff_add_card_eq_card z
    rw [card_image_of_injective _ o.injective] at g
    change m s₁.child + s₁.listed.card ≤ T.card + n₁ at h
    omega
  · intro e x r
    obtain ⟨f,y,p⟩ := w.sent _ _ r
    by_cases v : e ∈ T.image c.ord
    · obtain ⟨i,k,rfl⟩ := mem_image.mp v
      obtain ⟨q,t⟩ := mem_sdiff.mp k
      have a := d.protect q (p _ q rfl)
      obtain ⟨j,b,v⟩ := mem_image.mp a
      obtain rfl := o.injective v
      exact .inr ⟨_,mem_sdiff.mpr ⟨b,t⟩,rfl,((u.tracks.1 _ q).2.symm.trans y)⟩
    exact .inl (mem_sdiff.mpr ⟨f,v⟩)
  intro e x y v q
  exact (w.sent _ _ v).2.1.symm.trans (w.sent _ _ q).2.1

end Memo
end
end FastLDMI.Blocking.Route.Pipe
