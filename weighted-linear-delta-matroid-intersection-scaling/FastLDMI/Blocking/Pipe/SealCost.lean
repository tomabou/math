import FastLDMI.Blocking.Pipe.Reclaim

/-! A terminal annotation, a replayed alias or an extra charge set never increases the potential. -/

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

theorem Limit.confirm (l : Limit c m s₀ F p₀ n₀)
    (v : Ready A S L c okay p₀.next) (a : F ⊆ p₀.next.book.used)
    (r : wins q₀ = wins p₀.reply) :
    Limit c m s₀ F (p₀.confirm a₁ a₂ q₀) n₀ := by
  cases q₀
  · exact l.post v .attach a rfl r rfl
  exact l.relabel rfl r rfl

theorem Limit.connect (l : Limit c m s₀ F p₀ n₀)
    (v : Ready A S L c okay p₀.next) (a : F ⊆ p₀.next.book.used) :
    Limit c m s₀ F (p₀.connect a₁ a₂) n₀ := l.confirm v a rfl

theorem Limit.retire (l : Limit c m s₀ F p₀ n₀) :
    Limit c m s₀ F (p₀.retire U) n₀ := by
  refine l.relabel ?_ ?_ ?_ <;> unfold Notice.retire <;> split <;> rfl

theorem Limit.seal (l : Limit c m s₀ F p₀ n₀)
    (v : Ready A S L c okay p₀.next) (a : F ⊆ p₀.next.book.used) :
    Limit c m s₀ F ((p₀.seal T ψ a₁ a₂ U V).retire W) n₀ := by
  apply Limit.retire
  apply l.confirm v a
  cases p₀.reply <;> rfl

theorem Notice.charged : p₀.paid ⊆ (p₀.retire U).paid := by
  unfold retire
  split
  · exact subset_union_left
  exact Subset.rfl

theorem Notice.lost (n : (p₀.retire U).reply = .loss W) :
    U ⊆ (p₀.retire U).paid := by
  have e : (p₀.retire U).reply = p₀.reply := by unfold retire;split <;> rfl
  rw [e] at n
  unfold retire
  rw [n]
  exact subset_union_right

theorem Notice.exposed : p₀.paid ⊆ ((p₀.seal T ψ a₁ a₂ U V).retire W).paid :=
  Notice.charged (p₀:=p₀.seal T ψ a₁ a₂ U V)

end Memo
end
end FastLDMI.Blocking.Route.Pipe
