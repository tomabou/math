import FastLDMI.Blocking.Pipe.Walk

/-! The exact output state, charged pivots, reconstruction tree and traversal are determined by the earlier comparison policy. -/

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

namespace Deck
variable {δ : Deck I X}

variable {Y : Type} {y₀ y₁ y₂ : Y} {okay : Y → Prop} {reply : Reply I K}

variable {step : Child X Y I K} [DecidableEq K]
    {t₀ t₁ t₂ : Lane.Tree I}
omit [Fintype I]

theorem Walk.unique (u : Unique step) {ans₁ : Option (Plan I K)}
    (p : Walk δ L step b₀ y₀ tag x b₁ y₁ ans R t₀)
    (q : Walk δ L step b₀ y₀ tag x b₂ y₂ ans₁ V t₁) :
    b₁ = b₂ ∧ y₁ = y₂ ∧ ans = ans₁ ∧ R = V ∧ t₀ = t₁ := by
  induction p generalizing b₂ y₂ ans₁ V t₁ with
  | done z a =>
    cases q with
    | done _ b =>
      obtain ⟨rfl,rfl,rfl⟩ := u _ _ _ _ _ _ _ _ _ _ _ a b
      exact ⟨rfl,rfl,rfl,rfl,rfl⟩
    | win e | loss e => simp [z] at e
  | win z a ih =>
    cases q with
    | done e => simp [z] at e
    | win e b =>
      obtain rfl := Option.some.inj (z.symm.trans e)
      obtain ⟨rfl,rfl,f,rfl,rfl⟩ := ih b
      obtain rfl := Option.some.inj f
      exact ⟨rfl,rfl,rfl,rfl,rfl⟩
    | loss e b =>
      obtain rfl := Option.some.inj (z.symm.trans e)
      have f := (ih b).2.2.1
      contradiction
  | loss z a b ih jh =>
    cases q with
    | done e => simp [z] at e
    | win e p =>
      obtain rfl := Option.some.inj (z.symm.trans e)
      have f := (ih p).2.2.1
      contradiction
    | loss e p q =>
      obtain rfl := Option.some.inj (z.symm.trans e)
      obtain ⟨rfl,rfl,_,rfl,rfl⟩ := ih p
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := jh q
      exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Deck
end Memo
end
end FastLDMI.Blocking.Route.Pipe
