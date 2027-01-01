import FastLDMI.Blocking.Pipe.CompareValid

/-! Complete functional dependence of a replay result on the supplied tree and the chosen earlier policy. -/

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

theorem Compare.unique (u : Deck.Unique step)
    (p : Compare A S L c step φ ψ s₀ q p₁)
    (r : Compare A S L c step φ ψ s₀ q p₂) : p₁ = p₂ := by
  cases p with
  | skip v =>
    cases r with
    | skip z =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := v.unique u z
      rfl
    | flat n | win n | cont n => exact (v.not_clean n).elim
  | flat n h v =>
    cases r with
    | skip z => exact (z.not_clean n).elim
    | flat _ _ z =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := v.unique u z
      rfl
    | win _ z | cont _ z => simp [h] at z
  | win n h m p x =>
    cases r with
    | skip z => exact (z.not_clean n).elim
    | flat _ z => simp [h] at z
    | win _ g a b s =>
      obtain ⟨rfl,rfl,rfl⟩ := Lane.Tree.fork.inj (h.symm.trans g)
      obtain ⟨rfl,rfl⟩ := List.cons.inj (m.symm.trans a)
      obtain rfl := p.unique u b
      obtain rfl := Reply.win.inj (x.symm.trans s)
      rfl
    | cont _ g a b s =>
      obtain ⟨rfl,rfl,rfl⟩ := Lane.Tree.fork.inj (h.symm.trans g)
      obtain ⟨rfl,rfl⟩ := List.cons.inj (m.symm.trans a)
      obtain rfl := p.unique u b
      rw [x] at s
      contradiction
  | cont n h m p x v =>
    cases r with
    | skip z => exact (z.not_clean n).elim
    | flat _ z => simp [h] at z
    | win _ g a b s =>
      obtain ⟨rfl,rfl,rfl⟩ := Lane.Tree.fork.inj (h.symm.trans g)
      obtain ⟨rfl,rfl⟩ := List.cons.inj (m.symm.trans a)
      obtain rfl := p.unique u b
      rw [x] at s
      contradiction
    | cont _ g a b s d =>
      obtain ⟨rfl,rfl,rfl⟩ := Lane.Tree.fork.inj (h.symm.trans g)
      obtain ⟨rfl,rfl⟩ := List.cons.inj (m.symm.trans a)
      obtain rfl := p.unique u b
      obtain rfl := Reply.loss.inj (x.symm.trans s)
      obtain rfl := v.unique u d
      rfl

end Memo
end
end FastLDMI.Blocking.Route.Pipe
