import FastLDMI.Blocking.Pipe.Tier.NovelPool

/-! When two input keys are joined, a free key which survives does not pay for output. -/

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

omit [Fintype I]

def loose (c : Machine I X) (s : Tape X I K Y) (e : X) : ℕ :=
  if c.proxy s e = none then 1 else 0

theorem loose_cap :
    (c.available s₀ (insert e F)).card ≤ (c.available s₀ F).card + loose c s₀ e := by
  unfold loose Machine.available
  rw [filter_insert]
  split
  · exact card_insert_le ..
  exact le_rfl

theorem loose_two :
    (c.available s₀ (insert a₂ (insert a₁ F))).card ≤
    (c.available s₀ F).card + loose c s₀ a₁ + loose c s₀ a₂ :=
  loose_cap.trans (Nat.add_le_add_right loose_cap _)

theorem uncharged (u : c.proxy s₀ e = none)
    (v : c.proxy s₁ e = none) :
    (c.available s₀ (insert e F)).card + (c.available s₁ F).card =
      (c.available s₀ F).card + (c.available s₁ (insert e F)).card := by
  by_cases m : e ∈ F
  · rw [insert_eq_of_mem m]
  have h {s : Tape X I K Y} (x : c.proxy s e = none) :
      (c.available s (insert e F)).card = (c.available s F).card + 1 := by
    unfold Machine.available
    rw [filter_insert,if_pos x,card_insert_of_notMem (fun n => m (mem_filter.mp n).1)]
  rw [h u,h v]
  omega

theorem loose_demand
    (h : Limit c m s₀ (insert a₂ (insert a₁ O)) p₀ n₀)
    (e : p₀.reply = .loss W) :
    p₀.next.demand m + (c.available p₀.next O).card ≤
      s₀.demand m + (c.available s₀ O).card + loose c s₀ a₁ + loose c s₀ a₂ := by
  have a := h.demand
  rw [e,Machine.reserve,Machine.credit,bonus] at a
  have b : (c.available p₀.next O).card ≤
      (c.available p₀.next (insert a₂ (insert a₁ O))).card :=
    card_le_card (filter_subset_filter _ ((subset_insert ..).trans (subset_insert ..)))
  have q := loose_two (s₀:=s₀) (c:=c) (a₁:=a₁) (a₂:=a₂) (F:=O)
  omega

theorem free_demand
    (h : Limit c m s₀ (insert a₂ (insert a₁ O)) p₀ n₀)
    (e : p₀.reply = .loss W) (p : Clean c s₀ a₁ a₂)
    (x : c.proxy p₀.next a₁ = none) (y : c.proxy p₀.next a₂ = none) :
    p₀.next.demand m + (c.available p₀.next O).card ≤
      s₀.demand m + (c.available s₀ O).card := by
  have a := h.demand
  rw [e,Machine.reserve,Machine.credit,bonus] at a
  have b := uncharged (F:=insert a₁ O) p.2.2 y
  have d := uncharged (F:=O) p.2.1 x
  omega

end Novel
end Memo
end
end FastLDMI.Blocking.Route.Pipe

