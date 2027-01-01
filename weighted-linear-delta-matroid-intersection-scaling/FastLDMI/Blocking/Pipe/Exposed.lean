import FastLDMI.Blocking.Pipe.Swatch

/-! Exposure is supported on precisely the ordinary columns in scope. This continues to hold after a failed comparison. -/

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


theorem Exposed.more (g : Scheme T c.H φ A) (a : Exposed c T F φ)
    (u : Rich c φ s₀ F R) (p : V ⊆ R) (q : V ⊆ c.H) :
    Exposed c T F (over T φ V) := by
  intro i m
  by_cases t : i ∈ cluster T φ V
  · have s := (u.cluster g p q) _ (pin_minimal t)
    obtain ⟨j,v,e⟩ := mem_image.mp (in_cluster.mp t).2
    have r : c.ord (φ i) ∈ F := by
      rw [←e]
      exact (u.cover _ (p v) (q v)).2
    rw [over,repaint,if_pos t]
    exact .inr ⟨s,a.old m r⟩
  rw [over,repaint,if_neg t]
  exact a _ m

omit [Fintype I]
def foreign (c : Machine I X) (T : Finset I) (F : Finset X) (φ : I → I) :=
  (anchors c.H φ T).filter (fun i => c.ord i ∉ F)

def localNames (c : Machine I X) (T : Finset I) (F : Finset X) (φ : I → I) :=
  (anchors c.H φ T).filter (fun i => c.ord i ∈ F)

theorem Exposed.frozen (a : Exposed c T F φ) :
    foreign c T F φ = foreign c T F c.base := by
  ext i
  simp only [foreign,mem_filter,anchors_mem]
  constructor
  · rintro ⟨⟨⟨j,v,rfl⟩,h⟩,n⟩
    have t : φ j = c.base j := (a _ v).resolve_right fun e => n e.1
    exact ⟨⟨⟨j,v,t.symm⟩,h⟩,n⟩
  rintro ⟨⟨⟨j,v,rfl⟩,h⟩,n⟩
  have t : φ j = c.base j := (a _ v).resolve_right fun e => n e.2
  exact ⟨⟨⟨j,v,t⟩,h⟩,n⟩

theorem Exposed.count (a : Exposed c T F φ) :
    (localNames c T F φ).card + (foreign c T F c.base).card = (anchors c.H φ T).card := by
  rw [←a.frozen]
  exact card_filter_add_card_filter_not ..

end Memo
end
end FastLDMI.Blocking.Route.Pipe
