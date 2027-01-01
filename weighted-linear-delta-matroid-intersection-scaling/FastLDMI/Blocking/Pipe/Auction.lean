import FastLDMI.Blocking.Pipe.Witnesses

/-! At a split, a temporary residual is funded by the screened endpoint exactly when the right column is nonzero there. -/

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
omit [Fintype I]

def Job.account (j : Job I X K) (A : I → I → K) (s : Tape X I K Y)
    (k : I) (F : Finset X) :=
  if A j.lane.j k = 0 then F else loan F j.name (s.spare.headD j.name)

theorem Ready.head (u : Ready A S L c okay s₀) (n : 0 < s₀.spare.length) :
    s₀.spare.headD a₁ ∉ s₀.book.used := by
  obtain ⟨e,μ,z⟩ := room n
  rw [z,List.headD_cons]
  exact u.spare z

theorem Funded.peer (r : Funded c φ s₀ j₀ F R)
    (p : Clean c s₀ j₀.name (j₀.peer c)) :
    j₀.peer c ∈ j₀.account A s₀ k F := by
  unfold Job.account
  split
  · exact r.right
  exact lend r.right p.distinct.symm

theorem Funded.lend (u : Ready A S L c okay s₀) (ctx : Context A S L c φ ψ)
    (a : Admitted A S L c φ s₀ j₀)
    (p : Clean c s₀ j₀.name (j₀.peer c)) (r : Funded c φ s₀ j₀ F R)
    (t : Stage s₀ (j₀.load A s₀ k) 1)
    (w : Roof L c.H j₀.lane.x (A j₀.lane.j) R) :
    Rich c φ (j₀.load A s₀ k) (j₀.account A s₀ k F) R := by
  unfold Job.account
  split
  · exact r.toRich.stage t
  next e =>
    have n : s₀.spare.headD j₀.name ∈ (j₀.load A s₀ k).book.used := by
      rw [Job.load,if_neg e]
      exact mem_insert_self _ _
    exact r.toRich.loan u ctx t n p.2.1 (fun _ v z => r.paid a u w v z)

end Memo
end
end FastLDMI.Blocking.Route.Pipe
