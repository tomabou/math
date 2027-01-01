import FastLDMI.Blocking.Pipe.Tier.NovelMoreNames

/-! The copied names initially excluded from the pair count can occur only at active roots of the current slab. -/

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

omit [Fintype I] in

theorem copied (r : Mailroom c A S L U μ p budget n₁ Z ms)
    (g : U ⊆ L \ S) (t : Inlet c (L \ S) p ms e x)
    (v : e ∈ ((L \ S).image c.ord).image (p.rename c (L \ S)))
    (h : e ∉ U.image c.ord) :
    e ∈ (U ∩ c.H).image (p.copyTag ∘ c.ord) := by
  obtain ⟨a,b,w⟩ := mem_image.mp v
  have y : transmitted c (L \ S) μ a := .inl b
  cases t with
  | @bare i q _ => exact (r.wire.disjoint y (r.serial.runs _ q).2 w).elim
  | @named j z q =>
    obtain rfl := r.wire.injective y (r.sent _ _ q) w
    obtain ⟨i,u,rfl,_⟩ := (r.memo _ _ q).resolve_left
      (fun a => disjoint_left.mp r.extra a b)
    have x : ¬c.ord i ∈ ((L \ S) \ c.H).image c.ord := by
      intro v
      rw [Ports.rename,if_pos v] at h
      exact h (mem_image_of_mem _ u)
    have q : i ∈ c.H := by
      by_contra n
      exact x (mem_image_of_mem _ (mem_sdiff.mpr ⟨g u,n⟩))
    rw [Ports.rename,if_neg x]
    exact mem_image_of_mem _ (mem_inter.mpr ⟨u,q⟩)

def entrants (c : Machine I X) (T U : Finset I) (p : Ports X) :=
  U.image c.ord ∪ (T.image c.ord).image (p.rename c T)

theorem local_pair_cost (r : Mailroom c A S L U μ p budget n₁ Z ms)
    (g : U ⊆ L \ S) :
    pairs (U.image c.ord) (readMail p c S L ms) ≤
      pairs (entrants c (L \ S) U p) (readMail p c S L ms) + (U ∩ c.H).card := by
  refine increase_pairs.trans (Nat.add_le_add_left ?_ _)
  refine (card_le_card ?_).trans (card_image_le (f:=p.copyTag ∘ c.ord))
  intro e t
  obtain ⟨a,v⟩ := mem_inter.mp t
  obtain ⟨b,h⟩ := mem_sdiff.mp a
  obtain ⟨x,j⟩ := (labels_iff.mp b).resolve_left h
  exact copied r g (r.endpoints j).2 v h

end Novel
end Memo
end
end FastLDMI.Blocking.Route.Pipe

