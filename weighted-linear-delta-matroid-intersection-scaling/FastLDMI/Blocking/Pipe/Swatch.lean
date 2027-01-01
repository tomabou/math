import FastLDMI.Blocking.Pipe.TransitCompare

/-! Maintaining the provisional palette and the verified palette at successive outer comparisons. -/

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

def over (T : Finset I) (φ : I → I) (U : Finset I) :=
  repaint (cluster T φ U) φ

theorem Context.more (u : Guide A S L)
    (v : Context A S L c φ ψ) (b : Bound A S L W x y)
    (m : cluster (L \ S) φ V ⊆ W) :
    Context A S L c (over (L \ S) φ V) (over (L \ S) ψ W) := by
  obtain ⟨p,d,_⟩ := b
  refine ⟨v.scheme.merge cluster_full,v.truth.merge u d,?_⟩
  have s : Shadows (L \ S) ψ (over (L \ S) ψ W) := Full.merges cluster_full
  exact (v.shadow.chain s).same v.scheme cluster_full (fun _ a _ b =>
    repaint_eq (clustered d.sub (m a)) (clustered d.sub (m b)))

theorem Delivered.more (ctx : Context A S L c φ ψ)
    (u : Ready A S L c okay s₀) (r : Delivered A S L c okay φ s₀ q p₀)
    (e : p₀.reply = .loss W) :
    Context A S L c (over (L \ S) φ q.tree.visited) (over (L \ S) ψ W) := by
  have h := (Report.toVerified r).correct
  rw [e] at h
  exact ctx.more u.guide h.2 (Report.includes r _ e)

def Exposed (c : Machine I X) (T : Finset I) (F : Finset X) (φ : I → I) :=
  ∀ i ∈ T, φ i = c.base i ∨ (c.ord (φ i) ∈ F ∧ c.ord (c.base i) ∈ F)

theorem Exposed.start : Exposed c T F c.base := fun _ _ => .inl rfl

theorem Exposed.known (a : Exposed c T F φ) (v : i ∈ T)
    (e : c.ord (c.base i) ∈ F) : c.ord (φ i) ∈ F := by
  rcases a _ v with t|t
  · rw [t]
    exact e
  exact t.1

theorem Exposed.old (a : Exposed c T F φ) (v : i ∈ T)
    (e : c.ord (φ i) ∈ F) : c.ord (c.base i) ∈ F := by
  rcases a _ v with t|t
  · rw [←t]
    exact e
  exact t.2

theorem Exposed.mono (a : Exposed c T F φ) (v : F ⊆ G) :
    Exposed c T G φ := fun _ n => (a _ n).imp_right (fun ⟨w,t⟩ => ⟨v w,v t⟩)

end Memo
end
end FastLDMI.Blocking.Route.Pipe
