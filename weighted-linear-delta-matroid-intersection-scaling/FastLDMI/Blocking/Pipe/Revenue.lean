import FastLDMI.Blocking.Pipe.Leaf

/-! A failed bypass retires the deferred pivots of the entire skipped suffix tree. On success those pivots remain speculative and are not charged. -/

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

def Notice.retire (p : Notice X I K Y) (V : Finset I) : Notice X I K Y :=
  match p.reply with
  | .loss _ => {p with paid := p.paid ∪ V}
  | .win _ => p

theorem Notice.next_retire :
    (p₁.retire V).next = p₁.next := by unfold retire;split <;> rfl

theorem Notice.reply_retire :
    (p₁.retire V).reply = p₁.reply := by unfold retire;split <;> rfl

theorem Notice.visits_retire :
    (p₁.retire V).visits = p₁.visits := by unfold retire;split <;> rfl

theorem Report.retire (p : Report A S L c okay s₀ a₁ a₂ x y U c₀ p₁)
    (n : V ⊆ U) (h : Roof L c.H x y V) :
    Report A S L c okay s₀ a₁ a₂ x y U c₀ (p₁.retire V) := by
  unfold Notice.retire
  split
  · next W e =>
    have r := p.correct
    rw [e] at r
    refine ⟨⟨p.post,p.growth,?_,?_⟩,p.includes,p.paired⟩
    · change Correct _ _ _ _ _ _ p₁.reply
      rw [e]
      exact ⟨union_subset r.1 (n.trans (p.includes _ e)),r.2⟩
    refine ⟨union_subset p.roof.1 h.1,?_⟩
    intro i m f g j t
    exact (mem_union.mp t).elim (p.roof.2 _ m f g j) (h.2 _ m f g j)
  exact p

theorem Admitted.pending (ctx : Context A S L c φ ψ)
    (j : Admitted A S L c φ s₀ j₀) :
    Roof L c.H j₀.lane.x (A j₀.lane.j) j₀.tree.visited :=
  ⟨(j.route.bounds ctx.scheme j.lane).1.trans (ctx.scheme.later.trans sdiff_subset),
    fun i _ x y => j.route.top ctx.scheme j.lane ⟨x.mask,y⟩⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
