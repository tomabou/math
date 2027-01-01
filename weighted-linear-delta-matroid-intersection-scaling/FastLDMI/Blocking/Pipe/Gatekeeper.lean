import FastLDMI.Blocking.Pipe.Packet

/-! A separate component forest on incoming tags suppresses transitive comparisons before speculative expansion. -/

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
omit [Fintype I]

def fuse (z : X → X) (a b : X) := fun i => if z i = z b then z a else z i

def Agree (z : X → X) (b : Memo X I K) :=
  ∀ a c, z a = z c →
    a = c ∨ (a ∈ b.used ∧ c ∈ b.used ∧ b.key a = b.key c)

theorem Agree.start : Agree id b₀ := fun _ _ e => .inl e

theorem Agree.eq (a : Agree z₀ b₀) (v : z₀ a₁ = z₀ a₂) :
    b₀.key a₁ = b₀.key a₂ :=
  (a _ _ v).elim (congrArg _) (fun e => e.2.2)

theorem Agree.mono (a : Agree z₀ b₀) (p : Persists b₀ b₁) : Agree z₀ b₁ := by
  intro i j e
  rcases a _ _ e with h|⟨q,t,z⟩
  · exact .inl h
  exact .inr ⟨p.sub q,p.sub t,p.group _ q _ t z⟩

theorem Agree.adjacent (a : Agree z₀ b₀) (v : z₀ a₁ = z₀ a₂)
    (w : a₂ ∈ b₀.used) : a₁ ∈ b₀.used :=
  (a _ _ v).elim (fun e => e.symm ▸ w) (fun h => h.1)

theorem Agree.fuse (a : Agree z₀ b₀) (x : a₁ ∈ b₀.used)
    (y : a₂ ∈ b₀.used) (v : b₀.key a₁ = b₀.key a₂) :
    Agree (Memo.fuse z₀ a₁ a₂) b₀ := by
  intro i j e
  by_cases w : z₀ i = z₀ j
  · exact a _ _ w
  unfold Memo.fuse at e
  split at e <;> split at e
  · rename_i l r
    exact a _ _ (l.trans r.symm)
  · rename_i l _
    exact .inr ⟨a.adjacent l y,a.adjacent e.symm x,(a.eq l).trans (v.symm.trans (a.eq e))⟩
  · rename_i _ r
    exact .inr ⟨a.adjacent e x,a.adjacent r y,(a.eq e).trans (v.trans (a.eq r).symm)⟩
  exact (w e).elim

end Memo
end
end FastLDMI.Blocking.Route.Pipe
