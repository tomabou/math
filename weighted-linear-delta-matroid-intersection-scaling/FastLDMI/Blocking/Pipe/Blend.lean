import FastLDMI.Blocking.Pipe.Slope

/-! After a nonzero residual is compared, returning a failure also commits the original counterpart's name. A success uses the same plan. -/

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
variable [DecidableEq K]

def Tape.blend (s : Tape X I K Y) (a b e : X) :
    Option (Plan I K) → Tape X I K Y
  | some _ => s
  | none => s.attach a b (s.book.hold e)

theorem Outcome.blend (u : Outcome A S L c okay s₀ s₁ a₁ e x (reduce c.row c.H x y)
      ans R c₀)
    (p : Names s₀.book a₁ x) (q : Names s₀.book a₂ y)
    (v : Names s₀.book e (reduce c.row c.H x y))
    (f : Blank c.H (reduce c.row c.H x y)) :
    Outcome A S L c okay s₀ (s₁.blend a₁ a₂ e ans) a₁ a₂ x y ans R c₀ := by
  have z := u.growth.names p
  have w := u.growth.names q
  have r : Answer A S L s₁.book e x (reduce c.row c.H x y) R ans :=
    u.result.answer u.post.valid z (u.growth.names v)
  have t : Correct A S L x y R (response s₁.book e ans) := Correct.diff r
  have j := u.roof.change (z:=x) (w:=y) (fun _ _ m _ => m)
    (fun _ _ _ _ => Prior.blank f)
  cases ans with
  | some => exact ⟨u.post,u.growth,t,j⟩
  | none =>
    obtain ⟨a,b⟩ := u.post.attach z w t.2
    refine ⟨a,u.growth.chain b,⟨joined_key,?_⟩,j⟩
    change _ ⊆ (s₁.book.link a₁ a₂ (s₁.book.hold e)).hold a₂
    rw [inside (.inr rfl)]
    exact t.1.trans (subset_union_right.trans subset_union_left)

theorem simple (u : Ready A S L c okay s₀)
    (l : Names s₀.book a₁ x) (r : Names s₀.book a₂ y)
    (v : Bound A S L U x y) :
    Outcome A S L c okay s₀ (s₀.attach a₁ a₂ U) a₁ a₂ x y none ∅ 0 := by
  obtain ⟨a,b⟩ := u.attach l r v
  exact ⟨a,b,⟨joined_key,empty_subset _⟩,Roof.empty⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
