import FastLDMI.Blocking.Pipe.CallTrail

/-! An unallocated external name is protected from the local store of temporary labels. -/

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

variable {courier : Courier step} {base : I → I} {δ : Deck I X}

variable {j : Packet I X K} {z₀ z₁ z₂ : X → X}

variable {b : Receiver X I K Y} {a a' : Arrival X I K Y}
omit [Fintype I]

def Shield (s t : Tape X I K Y) :=
  ∀ a ∉ s.spare, a ∉ t.spare ∧ (a ∈ t.book.used → a ∈ s.book.used) ∧
    (a ∈ t.listed → a ∈ s.listed)

theorem Shield.same (v : s₁.spare = s₀.spare) (n : s₁.book.used = s₀.book.used)
    (l : s₁.listed = s₀.listed) :
    Shield s₀ s₁ := by
  intro a r
  rw [v,n,l]
  exact ⟨r,id,id⟩

theorem Shield.refl : Shield s₀ s₀ := .same rfl rfl rfl

theorem Shield.chain (l : Shield s₀ s₁) (r : Shield s₁ s₂) :
    Shield s₀ s₂ := by
  intro a n
  obtain ⟨m,f,e⟩ := l _ n
  obtain ⟨q,d,h⟩ := r _ m
  exact ⟨q,f ∘ d,e ∘ h⟩

theorem Shield.write (n : s₀.spare = e :: μ) {flag : Bool} :
    Shield s₀ (s₀.write e μ x flag) := by
  intro a t
  rw [n,List.mem_cons,not_or] at t
  refine ⟨t.2,fun v => (mem_insert.mp v).resolve_left t.1,?_⟩
  cases flag <;> simp [Tape.write,t.1]

theorem Submit.shield (p : Submit c L step s₀ tag a₁ e s₁ ans R tr) :
    Shield s₀ s₁ := by
  cases p with
  | run w => cases ans <;> exact .same rfl w.same rfl

theorem Relay.shield (p : Relay c L step s₀ a₁ a₂ s₁ ans R tr) :
    Shield s₀ s₁ := by
  cases p with
  | run _ w => exact w.shield

theorem Bypass.shield (p : Bypass c L step s₀ a₁ a₂ s₁ ans R tr) :
    Shield s₀ s₁ := by
  cases p with
  | same => exact .refl
  | right _ w => exact w.shield
  | left _ _ w => exact w.shield

theorem Prepare.shield (p : Prepare c L step s₀ a₁ a₂ s₁ ans R tr) :
    Shield s₀ s₁ := by
  cases p with
  | stop => exact .same rfl rfl rfl
  | @lift e μ _ _ _ _ _ n w =>
    have t : Shield s₀ (c.load s₀ a₁ a₂ e μ) := by
      unfold Machine.load
      split
      · exact (Shield.write (x:=c.delta s₀ a₁ a₂) (flag:=true) n).chain (Shield.same rfl rfl rfl)
      exact .write n
    exact (t.chain w.shield).chain (.same (by cases ans <;> rfl) (by cases ans <;> rfl) (by cases ans <;> rfl))

theorem FlatRun.shield (p : FlatRun c L step s₀ a₁ a₂ s₁ ans R tr) :
    Shield s₀ s₁ := by
  unfold FlatRun at p
  split at p <;> exact p.shield

end Memo
end
end FastLDMI.Blocking.Route.Pipe
