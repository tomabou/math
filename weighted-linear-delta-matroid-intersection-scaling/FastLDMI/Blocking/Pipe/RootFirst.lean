import FastLDMI.Blocking.Pipe.RootJobs

/-! First result at the root, and the justified second call after failure. -/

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

theorem Initial.actual (u : Ready A S L c okay s₀) (ctx : Context A S L c φ ψ)
    (v : Division A (L \ S) c φ q k t₁ t₂)
    (p : Initial A S L c okay φ ψ s₀ q e μ k t₁ p₁) :
    Correct A S L (A k) (Lane.residue q.x q.y k) p₁.paid
      (target L (fiber (L \ S) ψ k) (A k) p₁.reply) :=
  Lane.ordinary_view u.guide ctx.scheme ctx.truth ctx.shadow
    (ctx.scheme.later v.split.last.1) (v.contact ctx.scheme)
    (Lane.initial_view (x:=q.x) (y:=q.y) (Report.receipt p))

theorem Initial.loss (u : Ready A S L c okay s₀) (ctx : Context A S L c φ ψ)
    (v : Division A (L \ S) c φ q k t₁ t₂)
    (p : Initial A S L c okay φ ψ s₀ q e μ k t₁ p₁) (f : p₁.reply = .loss W) :
    Correct A S L (A k) (Lane.residue q.x q.y k) p₁.paid (.loss W) ∧
      q.firstSet (L \ S) φ k t₁ ⊆ W := by
  have h := p.actual u ctx v
  rw [f] at h
  exact ⟨h,Report.includes p _ f⟩

theorem Initial.next (u : Ready A S L c okay s₀) (ctx : Context A S L c φ ψ)
    (w : Supplied A S L c φ s₀ q)
    (v : Division A (L \ S) c φ q k t₁ t₂)
    (p : Initial A S L c okay φ ψ s₀ q e μ k t₁ p₁)
    (z : Stage s₀ (q.load s₀ e μ k) 1) (f : p₁.reply = .loss W) :
    Admitted A S L c φ p₁.next (q.second (L \ S) φ k t₁ t₂ W) := by
  obtain ⟨r,y⟩ := p.loss u ctx v f
  have t := z.chain (Report.toVerified p).growth
  obtain ⟨V,b⟩ := v.right
  have h := (Lane.joins u.guide ctx.scheme v.split).lead
  refine ⟨v.left.follow ctx.scheme v.split.last.1,?_,
    Lane.follow_align r.2 y (v.contact ctx.scheme) h,?_⟩
  · simp only [Argument.second,Lane.follow,Lane.pivoting]
    split
    · exact t.names w.x
    exact t.names w.y
  have n := b.report
  rw [n] at b
  exact b

end Memo
end
end FastLDMI.Blocking.Route.Pipe
