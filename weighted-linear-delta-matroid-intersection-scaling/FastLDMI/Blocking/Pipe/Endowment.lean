import FastLDMI.Blocking.Pipe.Launch

/-! Retrospective active ordinary roots. Only native roots can lack a lower proxy at launch. -/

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

def Native (c : Machine I X) (T U : Finset I) : Prop :=
  U ⊆ T ∧ ∀ i ∈ U, c.base i = i

structure Quiet (courier : Courier step) (m : Y → ℕ) (s : Y) : Prop where
  empty : ∀ a x, ¬courier.seen s a x
  calls : courier.calls s = 0
  meter : m s = 0

theorem Native.access (u : Native c T U) (o : StrictAnti c.ord) :
    Access c T (U.image c.ord) := by
  refine ⟨o,?_⟩
  intro i _ m
  obtain ⟨j,h,e⟩ := mem_image.mp m
  obtain rfl := o.injective e
  exact u.2 _ h

theorem Layout.traced (p : Layout c T n₀ μ) (u : Native c T U)
    (q : Quiet courier m y₀) :
    Traced c T (U.image c.ord) courier (c.launch T A y₀ μ) := by
  refine ⟨u.access p.order,.start,image_mono _ u.1,
    ⟨⟨Machine.base_catalog p.order,fun _ _ r => (q.empty _ _ r).elim⟩,?_⟩⟩
  intro i _ v
  obtain ⟨j,h,e⟩ := mem_image.mp v
  obtain rfl := p.order.injective e
  exact (mem_sdiff.mp h).2

theorem Native.unlisted (u : Native c T U) :
    (c.available (c.launch T A y₀ μ).tape (U.image c.ord)).card ≤
    (U ∩ c.H).card := by
  apply le_trans _ (show ((U ∩ c.H).image c.ord).card ≤ _ from card_image_le)
  apply card_le_card
  intro a w
  obtain ⟨v,t⟩ := mem_filter.mp w
  obtain ⟨i,h,rfl⟩ := mem_image.mp v
  refine mem_image_of_mem _ (mem_inter.mpr ⟨h,?_⟩)
  by_contra n
  exact find_empty t _ (mem_image_of_mem c.ord (mem_sdiff.mpr ⟨u.1 h,n⟩)) rfl

theorem Layout.listed (p : Layout c T n₀ μ) :
    (c.launch T A y₀ μ).tape.listed.card = (T \ c.H).card :=
  card_image_of_injective _ p.order.injective

end Memo
end
end FastLDMI.Blocking.Route.Pipe
