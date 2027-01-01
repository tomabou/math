import FastLDMI.Blocking.Pipe.StageResult

/-! Chronological messages on a single inter-stage channel. A successful reply ends the transcript. -/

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
omit [Fintype I]

structure Mail (X I K : Type) where
  number : ℕ
  tag : Option X
  anchor : X
  x : I → K
  y : I → K

def Mail.mark (j : Mail X I K) (e : X) (z : I → K) :=
  (e = j.anchor ∧ z = j.y) ∨ (j.tag = some e ∧ z = j.x)

def Mail.anonymous (j : Mail X I K) : Bool := j.tag.isNone

def Mail.real (j : Mail X I K) (L : Finset I) :=
  Signal L j.x

inductive Transcript (step : Deck.Child X Y I K) (idx : Y → ℕ) :
    Y → List (Mail X I K) → Y → Finset I → Bool → Prop where
  | stop {u} : Transcript step idx u [] u ∅ false
  | won {u v t a x y p R} : step u t a x y v (.win p) R →
      Transcript step idx u [⟨idx u,t,a,x,y⟩] v R true
  | pass {u v w t a x y W R ms U z} : step u t a x y v (.loss W) R →
      Transcript step idx v ms w U z →
      Transcript step idx u (⟨idx u,t,a,x,y⟩ :: ms) w (R ∪ U) z
  | pad {u v ms U V z} : Transcript step idx u ms v U z → U ⊆ V →
      Transcript step idx u ms v V z

variable {ms ns : List (Mail X I K)} {idx : Y → ℕ} {win : Bool} {y₂ : Y}

theorem Transcript.append (p : Transcript step idx y₀ ms y₁ R false)
    (q : Transcript step idx y₁ ns y₂ U win) :
    Transcript step idx y₀ (ms ++ ns) y₂ (R ∪ U) win := by
  generalize h : false = z at p
  induction p with
  | stop => simpa using q
  | won => contradiction
  | pass v t ih =>
    rw [union_assoc,List.cons_append]
    exact .pass v (ih q h)
  | pad _ s ih => exact .pad (ih q h) (union_subset_union s Subset.rfl)

theorem Trail.transcript (p : Trail step y₀ y₁ R win) (idx : Y → ℕ) :
    ∃ ms, Transcript step idx y₀ ms y₁ R win := by
  induction p with
  | stay => exact ⟨_,.stop⟩
  | @one _ _ _ _ _ _ q _ t =>
    cases q with
    | win => exact ⟨_,.won t⟩
    | loss =>
      have f := Transcript.pass (idx:=idx) t (.stop)
      rw [union_empty] at f
      exact ⟨_,f⟩
  | more _ _ ih jh =>
    obtain ⟨_,u⟩ := ih
    obtain ⟨_,v⟩ := jh
    exact ⟨_,u.append v⟩
  | pad _ s ih =>
    obtain ⟨_,u⟩ := ih
    exact ⟨_,u.pad s⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
