import FastLDMI.Blocking.Pipe.FirstActual

/-! After the first failed reply, continuation uses only a pointer to the selected right representative and the first child's computed envelope. -/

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

def laterJob (A : I → I → K) (S L : Finset I) (c : Machine I X) (φ : I → I)
    (j : Job I X K) (k : I) (t₁ t₂ : Lane.Tree I) (W : Finset I) :=
  j.second A c k (firstSet A (L \ S) φ j.lane k t₁) W t₂

theorem Opened.next (u : Ready A S L c okay s₀) (ctx : Context A S L c φ ψ)
    (j : Admitted A S L c φ s₀ j₀)
    (a : Parts A (L \ S) c φ j₀.lane k t₁ t₂)
    (p : Opened A S L c okay φ ψ s₀ j₀ k t₁ p₁)
    (z : Stage s₀ (j₀.load A s₀ k) 1)
    (e : p₁.reply = .loss W) :
    Admitted A S L c φ p₁.next (laterJob A S L c φ j₀ k t₁ t₂ W) := by
  obtain ⟨r,f⟩ := p.loss u ctx a e
  have t := z.chain (Report.toVerified p).growth
  obtain ⟨V,b⟩ := a.right
  refine ⟨a.left.valid_second ctx.scheme j.lane a.split,?_,
    j.align.close u.guide j.lane r.2 f (a.contact ctx.scheme),?_⟩
  · simp only [laterJob,Job.second,Lane.second]
    split
    · exact t.names j.name
    exact t.names (j.peer u)
  have n := b.report
  rw [n] at b
  exact b

theorem room_first (e : j₀.tree = .fork k t₁ t₂)
    (m : units j₀.tree ≤ s₀.spare.length) (z : Stage s₀ s₁ 1) :
    units t₁ ≤ s₁.spare.length := by
  have t := z.space
  rw [Job.units e] at m
  omega

theorem room_second (e : j₀.tree = .fork k t₁ t₂)
    (m : units j₀.tree ≤ s₀.spare.length) (z : Stage s₀ s₁ 1)
    (q : Stage s₁ s₂ (units t₁)) : units t₂ ≤ s₂.spare.length := by
  have t := z.space
  have r := q.space
  rw [Job.units e] at m
  omega

end Memo
end
end FastLDMI.Blocking.Route.Pipe
