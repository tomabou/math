import FastLDMI.Blocking.Pipe.Parts

/-! Only the nontrivial residual of the first visit consumes an auxiliary slot. The alternative orientation reuses ordinary labels. -/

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

theorem Admitted.load (u : Ready A S L c okay s₀)
    (g : Scheme (L \ S) c.H φ A) (j : Admitted A S L c φ s₀ j₀)
    (r : Lane.Splice j₀.lane A c.H k)
    (m : 0 < s₀.spare.length) :
    Ready A S L c okay (j₀.load A s₀ k) ∧ Stage s₀ (j₀.load A s₀ k) 1 ∧
    Names (j₀.load A s₀ k).book ((j₀.first A (L \ S) c φ ψ s₀ k t₁).name)
      (Lane.first (L \ S) φ A j₀.lane k).x := by
  by_cases n : A j₀.lane.j k = 0
  · simp only [Job.load,Job.first,Lane.first,n,if_true,Lane.pair]
    refine ⟨u,Stage.refl.inc (by decide),?_⟩
    split
    · exact u.tracks.ordinary _ (g.roots _ (g.later r.last.1)).1
    exact j.peer u
  obtain ⟨e,μ,a⟩ := room m
  have y := (Lane.joins u.guide u.diag r).2.2.2.2.2 n
  obtain ⟨g,t⟩ := u.write (flag:=false) a y (by simp)
  simp only [Job.load,Job.first,Lane.first,if_neg n,a,List.headD_cons,List.tail_cons]
  exact ⟨g,t,new_name⟩

theorem Admitted.open (u : Ready A S L c okay s₀) (ctx : Context A S L c φ ψ)
    (j : Admitted A S L c φ s₀ j₀)
    (p : Parts A (L \ S) c φ j₀.lane k t₁ t₂) (m : 0 < s₀.spare.length) :
    Ready A S L c okay (j₀.load A s₀ k) ∧ Stage s₀ (j₀.load A s₀ k) 1 ∧
    Admitted A S L c φ (j₀.load A s₀ k) (j₀.first A (L \ S) c φ ψ s₀ k t₁) := by
  obtain ⟨g,t,n⟩ := j.load (ψ:=ψ) (t₁:=t₁) u ctx.scheme p.split m
  exact ⟨g,t,j.lane.open ctx.scheme p.split,n,
    j.align.open u.guide ctx.scheme ctx.truth ctx.shadow j.lane p.split,p.left⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
