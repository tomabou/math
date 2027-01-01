import FastLDMI.Blocking.Pipe.RootBorrow

/-! One complete B-stage comparison, indexed by the tree already emitted by A. -/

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
omit [Fintype I]

inductive Compare (A : I → I → K) (S L : Finset I) (c : Machine I X)
    (step : Deck.Child X Y I K) (φ ψ : I → I) (s : Tape X I K Y) (q : Argument I X K) :
    Notice X I K Y → Prop
  | skip {u p R t} :
      Bypass c L step s q.a q.b u p R t →
      Compare A S L c step φ ψ s q (q.seal S L ψ (Notice.out u q.b p R t))
  | flat {u p R t} :
      Clean c s q.a q.b →
      q.tree = .leaf →
      FlatRun c L step s q.a q.b u p R t →
      Compare A S L c step φ ψ s q (q.seal S L ψ (Notice.out u q.b p R t))
  | win {e μ k t₁ t₂ p π} :
      Clean c s q.a q.b →
      q.tree = .fork k t₁ t₂ →
      s.spare = e :: μ →
      Visit A S L c step φ ψ (q.load s e μ k) (q.first (L \ S) φ ψ e k t₁) p →
      p.reply = .win π →
      Compare A S L c step φ ψ s q (q.seal S L ψ (wonNotice A S L ψ k p π))
  | cont {e μ k t₁ t₂ p W v} :
      Clean c s q.a q.b →
      q.tree = .fork k t₁ t₂ →
      s.spare = e :: μ →
      Visit A S L c step φ ψ (q.load s e μ k) (q.first (L \ S) φ ψ e k t₁) p →
      p.reply = .loss W →
      Visit A S L c step φ ψ p.next (q.second (L \ S) φ k t₁ t₂ W) v →
      Compare A S L c step φ ψ s q (q.seal S L ψ ((q.cont L k W p v).connect e (q.lender k)))

theorem room_one (e : q.tree = .fork k t₁ t₂)
    (m : units q.tree ≤ s₀.spare.length) (z : Stage s₀ s₁ 1) :
    units t₁ ≤ s₁.spare.length := by
  have t := z.space
  rw [Argument.units e] at m
  omega

theorem room_two (e : q.tree = .fork k t₁ t₂)
    (m : units q.tree ≤ s₀.spare.length) (z : Stage s₀ s₁ 1)
    (p : Stage s₁ s₂ (units t₁)) : units t₂ ≤ s₂.spare.length := by
  have t := z.space
  have r := p.space
  rw [Argument.units e] at m
  omega

end Memo
end
end FastLDMI.Blocking.Route.Pipe
