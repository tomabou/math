import FastLDMI.Blocking.Pipe.LookAhead

/-! Driver A emits the annotated preorder using two unwinding tickets at each branch. Early and late subrequests use the same stack frames as the diagonal recurrence. -/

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

variable {j : Packet I X K} {z₀ z₁ : X → X}
    {sl : Lane I K} {tree : Lane.Tree I}

open Spool
namespace Conveyor
omit [Fintype I]

theorem search_print (h : Lane.Search c.row T c.H φ A sl tree U)
    (v : ContextA I K) (z : X → X) (n : ℕ) :
    ∃ m, n+2 ≤ m ∧ Print (inspect A T c) (toll φ)
      (.look φ z sl v) (word X K tree) n (.back φ z U v) m := by
  induction h generalizing n v with
  | done e =>
    exact ⟨_,le_rfl,.mark (by simp [inspect,e] <;> rfl) .stop⟩
  | @fork b k t₁ t₂ V W e l r ih jh =>
    obtain ⟨u,g,a⟩ := ih (.left b k v) (n+2)
    obtain ⟨m,d,b₀⟩ := jh (.right b v) (u-1)
    cases u with
    | zero => omega
    | succ u =>
      cases m with
      | zero => omega
      | succ m =>
        refine ⟨m,by omega,.mark (by simp [inspect,e] <;> rfl) ?_⟩
        have y : Print (inspect A T c) (toll φ)
            (.back φ z W (.right b v)) [] (m+1) (.back φ z (b.Seats ∪ W) v) m :=
          .unwind rfl .stop
        have x := b₀.concat y
        rw [List.append_nil] at x
        exact a.concat (.unwind rfl x)

theorem ask_print (h : Lane.Ask c.row T c.H φ A x y tree U)
    (z : X → X) (n : ℕ) :
    ∃ m, Print (inspect A T c) (toll φ)
      (.root φ z x y) (word X K tree) n (.idle (repaint U φ) z) m := by
  cases h with
  | done e =>
    exact ⟨_,.mark (by simp [inspect,e] <;> rfl) (.unwind rfl .stop)⟩
  | @fork k t₁ t₂ V W e l r =>
    obtain ⟨u,g,a⟩ := search_print l (.root x y k) z (n+2)
    obtain ⟨m,d,b₀⟩ := search_print r .stop z (u-1)
    cases u with
    | zero => omega
    | succ u =>
      cases m with
      | zero => omega
      | succ m =>
        refine ⟨m,.mark (by simp [inspect,e] <;> rfl) ?_⟩
        have y : Print (inspect A T c) (toll φ)
            (.back φ z U .stop) [] (m+1) (.idle (repaint U φ) z) m :=
          .unwind rfl .stop
        have x := b₀.concat y
        rw [List.append_nil] at x
        exact a.concat (.unwind rfl x)

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
