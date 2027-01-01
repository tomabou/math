import FastLDMI.Blocking.Pipe.Committed

/-! An earlier proxy can replace a live opponent without disturbing any inherited row ceiling. Restoration is recorded against the post-comparison group. -/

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

def Machine.proxy (c : Machine I X) (s : Tape X I K Y) (a : X) :=
  find c.slot s.listed s.book a

def Machine.replace (c : Machine I X) (s : Tape X I K Y) (a : X) :=
  select c.slot s.listed s.book a

theorem Ready.replace (u : Ready A S L c okay s₀) (v : a₁ ∈ s₀.book.used) :
    let j := c.replace s₀ a₁
    j ∈ s₀.book.used ∧ s₀.book.key j = s₀.book.key a₁ ∧
      Offered s₀.book s₀.listed (s₀.book.val j) (c.proxy s₀ a₁) :=
  picked u.known v

theorem Ready.prior (u : Ready A S L c okay s₀) (v : Names s₀.book a₁ x)
    (q : Prior c.H x i) :
    Prior c.H (s₀.book.val (c.replace s₀ a₁)) i := by
  have e := (u.replace v.1).2.2
  cases f : c.proxy s₀ a₁ with
  | none =>
    have m : c.replace s₀ a₁ = a₁ := by
      change (c.proxy s₀ a₁).getD _ = _
      rw [f];rfl
    rw [m,v.2];exact q
  | some a =>
    rw [f] at e
    rw [←e.2]
    exact Prior.blank (u.known _ e.1).2

theorem Outcome.replace (u : Ready A S L c okay s₀) (v : Names s₀.book a₁ x)
    (r : Outcome A S L c okay s₀ s₁ (c.replace s₀ a₁) a₂
      (s₀.book.val (c.replace s₀ a₁)) y ans R c₀) :
    Outcome A S L c okay s₀ s₁ a₁ a₂ x y (wrap s₁.book L a₁ x ans) R c₀ := by
  obtain ⟨n,e,_⟩ := u.replace v.1
  have p := r.growth.progress
  have s := substitute u.guide r.post.valid (p.names v) (p.value _ n)
    (p.group _ v.1 _ n e.symm) r.result
  exact ⟨r.post,r.growth,s.down subset_union_right,
    r.roof.change (fun _ _ t _ => u.prior v t) (fun _ _ _ t => t)⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
