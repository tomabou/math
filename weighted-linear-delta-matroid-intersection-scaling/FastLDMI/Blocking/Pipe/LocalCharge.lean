import FastLDMI.Blocking.Pipe.Exposed

/-! Every additional split in a failed query consumes one of the exposed local roots. -/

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

theorem Compare.local_charge (ctx : Context A S L c φ ψ)
    (u : Supplied A S L c φ s₀ q) (v : Compare A S L c step φ ψ s₀ q p₀)
    (a : Exposed c (L \ S) F φ) (r : Rich c φ s₀ F p₀.paid)
    (w : p₀.reply = .loss W) :
    let t := over (L \ S) φ q.tree.visited
    Exposed c (L \ S) F t ∧
    q.tree.splits + (localNames c (L \ S) F t).card ≤
      (localNames c (L \ S) F φ).card + 1 := by
  have b := a.more ctx.scheme r (v.retired w) (u.route.here ctx.scheme)
  refine ⟨b,?_⟩
  have z : q.tree.splits - 1 + (anchors c.H (over (L \ S) φ q.tree.visited) (L \ S)).card ≤
      (anchors c.H φ (L \ S)).card := u.route.charge ctx.scheme
  rw [←a.count,←b.count] at z
  omega

omit [Fintype I] in
theorem local_cap (h : Function.Injective c.ord) :
    (localNames c T F φ).card ≤ F.card := by
  rw [←card_image_of_injective _ h]
  exact card_le_card (image_subset_iff.mpr (fun _ t => (mem_filter.mp t).2))

end Memo
end
end FastLDMI.Blocking.Route.Pipe
