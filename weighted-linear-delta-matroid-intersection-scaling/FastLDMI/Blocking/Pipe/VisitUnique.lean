import FastLDMI.Blocking.Pipe.VisitFinite

/-! Determinism of the replay notice, including recursive calls that suppress a planned suffix subtree. -/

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

theorem Visit.unique (u : Deck.Unique step)
    (p : Visit A S L c step φ ψ s₀ j₀ p₁)
    (q : Visit A S L c step φ ψ s₀ j₀ p₂) : p₁ = p₂ := by
  induction p generalizing p₂ with
  | skip v =>
    cases q with
    | skip z =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := v.unique u z
      rfl
    | empty n | flat n | win n | cont n => exact (v.not_clean n).elim
  | empty n h e =>
    cases q with
    | skip v => exact (v.not_clean n).elim
    | empty => rfl
    | flat _ _ f => exact (f e).elim
    | win _ z | cont _ z => simp [h] at z
  | flat n h f a v =>
    cases q with
    | skip z => exact (z.not_clean n).elim
    | empty _ _ e => exact (f e).elim
    | flat _ _ _ b z =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj (a.symm.trans b)
      obtain ⟨rfl,rfl,rfl,rfl⟩ := v.unique u z
      rfl
    | win _ z | cont _ z => simp [h] at z
  | win n h p r ih =>
    cases q with
    | skip z => exact (z.not_clean n).elim
    | empty _ z | flat _ z => simp [h] at z
    | win _ g b s =>
      obtain ⟨rfl,rfl,rfl⟩ := Lane.Tree.fork.inj (h.symm.trans g)
      obtain rfl := ih b
      obtain rfl := Reply.win.inj (r.symm.trans s)
      rfl
    | cont _ g b s =>
      obtain ⟨rfl,rfl,rfl⟩ := Lane.Tree.fork.inj (h.symm.trans g)
      obtain rfl := ih b
      rw [r] at s
      contradiction
  | cont n h p r v ih jh =>
    cases q with
    | skip z => exact (z.not_clean n).elim
    | empty _ z | flat _ z => simp [h] at z
    | win _ g b s =>
      obtain ⟨rfl,rfl,rfl⟩ := Lane.Tree.fork.inj (h.symm.trans g)
      obtain rfl := ih b
      rw [r] at s
      contradiction
    | cont _ g b s c =>
      obtain ⟨rfl,rfl,rfl⟩ := Lane.Tree.fork.inj (h.symm.trans g)
      obtain rfl := ih b
      obtain rfl := Reply.loss.inj (r.symm.trans s)
      obtain rfl := jh c
      rfl

end Memo
end
end FastLDMI.Blocking.Route.Pipe
