import FastLDMI.Blocking.Pipe.Service

/-! Serial numbers of forwarded requests remain disjoint even if their left tags are absent. -/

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

variable {qs rs : List (Packet I X K)} {b₁ b₂ : Receiver X I K Y}
    {a₀ a₁ a₂ : Arrival X I K Y}

variable {ys zs : List (Arrival X I K Y)}

variable {ms ns : List (Mail X I K)} {idx : Y → ℕ} {win : Bool} {y₂ : Y}
    {letter : Mail X I K}

variable {sink : Sink X Y I K} {s t t' : Journal X Y I K}


structure Numbered (ms : List (Mail X I K)) (k n : ℕ) : Prop where
  runs : ∀ j ∈ ms, k ≤ j.number ∧ j.number < n
  distinct : ∀ i ∈ ms, ∀ j ∈ ms, i.number = j.number → i = j

theorem Numbered.cons (p : Numbered ms (letter.number + 1) n₁)
    (v : letter.number < n₁) : Numbered (letter :: ms) letter.number n₁ := by
  constructor
  · intro j m
    rcases List.mem_cons.mp m with rfl | h
    · exact ⟨le_rfl,v⟩
    exact ⟨(Nat.le_succ _).trans (p.runs _ h).1,(p.runs _ h).2⟩
  intro i x j y e
  rcases List.mem_cons.mp x with rfl|g <;> rcases List.mem_cons.mp y with rfl|h
  · rfl
  · have l := (p.runs _ h).1;omega
  · have l := (p.runs _ g).1;omega
  exact p.distinct _ g _ h e

theorem Transcript.serial (p : Transcript (logged sink) Journal.serial s ms t R win) :
    t.serial = s.serial + ms.length := by
  simp only [Journal.serial,p.log,List.length_append]

theorem Transcript.indexed (p : Transcript (logged sink) Journal.serial s ms t R win) :
    Numbered ms s.serial t.serial := by
  induction p with
  | stop => exact ⟨by simp,by simp⟩
  | won v =>
    refine Numbered.cons ⟨by simp,by simp⟩ ?_
    simp [Journal.serial,v.1]
  | pass v p ih =>
    have g := p.serial
    simp only [Journal.serial,v.1,List.length_append,List.length_singleton] at ih g
    exact Numbered.cons ih (by simp [Journal.serial,g];omega)
  | pad _ _ ih => exact ih

end Memo
end
end FastLDMI.Blocking.Route.Pipe
