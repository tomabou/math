import FastLDMI.Blocking.Pipe.Accessory

/-! When the earlier ordinary endpoint is active, the left endpoint lends its available name to the residual until the fork is closed. -/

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

def Job.returnName (j : Job I X K) (A : I → I → K) (s : Tape X I K Y)
    (k : I) (p : Notice X I K Y) :=
  if A j.lane.j k = 0 then p else p.connect (s.spare.headD j.name) j.name

theorem Admitted.returnName (j : Admitted A S L c φ s₀ j₀)
    (z : Persists (j₀.load A s₀ k).book p₀.next.book)
    (p : Verified A S L c okay s₀ j₀.lane.x (A j₀.lane.j) c₀ p₀)
    (d : ∀ W, p₀.reply = .loss W → j₀.right ⊆ W) :
    Verified A S L c okay s₀ j₀.lane.x (A j₀.lane.j) c₀ (j₀.returnName A s₀ k p₀) := by
  unfold Job.returnName
  split
  · exact p
  next e =>
    have t : Names (j₀.load A s₀ k).book (s₀.spare.headD j₀.name)
        (later (A j₀.lane.j) j₀.lane.screen k) := by
      rw [Job.load,if_neg e]
      exact new_name
    apply p.connect (z.names t) (p.growth.names j.name)
    intro W q
    have l := p.correct
    rw [q] at l
    have v := j.align.right.trans (d _ q)
    obtain ⟨r,g,a,b⟩ := l.2
    have s : Along (L \ W) r j₀.lane.screen := by
      obtain ⟨u,f⟩ := a
      refine ⟨u,fun i n => ?_⟩
      have h : i ∉ j₀.lane.r := fun y => (mem_sdiff.mp n).2 (v y)
      exact (if_neg h).trans (f i n)
    exact ⟨_,g,b.sub_mul s,a⟩

theorem Job.owed (e : (j₀.cont A L k W p₁ p₂).reply = .loss U) : j₀.right ⊆ U := by
  simp only [Job.cont] at e
  cases t : p₂.reply with
  | win => rw [t] at e;contradiction
  | loss V =>
    rw [t] at e
    obtain rfl := Reply.loss.inj e
    exact subset_union_left

end Memo
end
end FastLDMI.Blocking.Route.Pipe
