import FastLDMI.Blocking.Pipe.SecondCredit

/-! At most one extra group can be introduced by a temporary name at this split. -/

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


theorem Limit.parent (u : Ready A S L c okay s₀) (n : 0 < s₀.spare.length)
    (p : Clean c s₀ j₀.name (j₀.peer c)) (r : Funded c φ s₀ j₀ F R)
    (t : Stage s₀ (j₀.load A s₀ k) 1)
    (v : Ready A S L c okay p₀.next)
    (a : j₀.account A s₀ k F ⊆ p₀.next.book.used)
    (w : Limit c m (j₀.load A s₀ k) (j₀.account A s₀ k F) p₀ n₀) :
    Limit c m s₀ F (j₀.returnName A s₀ k p₀) (n₀ + 1) := by
  by_cases e : A j₀.lane.j k = 0
  · rw [Job.load,Job.account,if_pos e,if_pos e] at w
    rw [Job.returnName,if_pos e]
    exact w.weaken (Nat.le_succ _)
  rw [Job.returnName,if_neg e]
  have l := w.connect (a₁:=s₀.spare.headD j₀.name) (a₂:=j₀.name) v a
  rw [Job.account,if_neg e] at l
  refine Limit.reclaim u t ?_ r.active r.left (u.head n) p.2.1 l ?_
  · rw [Job.load,if_neg e];rfl
  exact fun _ z => Notice.connect_key z

omit [Fintype I]
theorem Job.return_win :
    j₀.returnName A s₀ k (wonNotice A S L ψ k p₁ plan) = wonNotice A S L ψ k p₁ plan := by
  unfold returnName
  split <;> rfl

theorem Limit.join (l : Limit c m s₀ F p₀ n₀)
    (e : p₀.reply = .loss W) (r : Limit c m p₀.next F p₁ n₁) :
    Limit c m s₀ F (j₀.cont A L k W p₀ p₁) (n₀ + n₁) := by
  refine l.chain e r rfl ?_ rfl
  simp only [Job.cont]
  cases p₁.reply <;> rfl

theorem Job.original :
    p₀.paid ⊆ (j₀.returnName A s₀ k p₀).paid := by
  unfold returnName
  split <;> exact Subset.rfl

end Memo
end
end FastLDMI.Blocking.Route.Pipe
