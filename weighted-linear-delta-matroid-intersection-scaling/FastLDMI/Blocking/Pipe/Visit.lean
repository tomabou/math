import FastLDMI.Blocking.Pipe.LeafReturn

/-! Closed replay rules for the interior of a planned suffix tree. Entered left and right children both carry the evolving earlier service state. -/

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
omit [Fintype I]

inductive Visit (A : I → I → K) (S L : Finset I) (c : Machine I X)
    (step : Deck.Child X Y I K) (φ ψ : I → I) :
    Tape X I K Y → Job I X K → Notice X I K Y → Prop
  | skip {s j u p R t} :
      Bypass c L step s (Job.name j) (j.peer c) u p R t →
      Visit A S L c step φ ψ s j
        (j.seal S L c ψ (Notice.out u (j.peer c) p R t))
  | empty {s j} :
      Clean c s (Job.name j) (j.peer c) →
      j.tree = .leaf →
      j.test c L = none →
      Visit A S L c step φ ψ s j (j.seal S L c ψ (j.empty s))
  | flat {s j e μ u p R t} :
      Clean c s (Job.name j) (j.peer c) →
      j.tree = .leaf →
      j.test c L ≠ none →
      s.spare = e :: μ →
      FlatRun c L step (j.wipe s e μ) e (j.peer c) u p R t →
      Visit A S L c step φ ψ s j (j.seal S L c ψ (j.returned c u p R t))
  | win {s j k t₁ t₂ p π} :
      Clean c s (Job.name j) (j.peer c) →
      j.tree = .fork k t₁ t₂ →
      Visit A S L c step φ ψ (j.load A s k) (initialJob A S L c φ ψ s j k t₁) p →
      p.reply = .win π →
      Visit A S L c step φ ψ s j (j.seal S L c ψ (wonNotice A S L ψ k p π))
  | cont {s j k t₁ t₂ p W q} :
      Clean c s (Job.name j) (j.peer c) →
      j.tree = .fork k t₁ t₂ →
      Visit A S L c step φ ψ (j.load A s k) (initialJob A S L c φ ψ s j k t₁) p →
      p.reply = .loss W →
      Visit A S L c step φ ψ p.next (laterJob A S L c φ j k t₁ t₂ W) q →
      Visit A S L c step φ ψ s j (j.seal S L c ψ (j.returnName A s k (j.cont A L k W p q)))

theorem units_pos (t : Lane.Tree I) : 0 < units t := by
  unfold units
  omega

end Memo
end
end FastLDMI.Blocking.Route.Pipe
