import FastLDMI.Blocking.Pipe.CompareUnique

/-! Two potentials for a suffix pass. The first counts remaining name tickets, the second also includes the number of current groups. -/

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

def Machine.available (c : Machine I X) (s : Tape X I K Y) (F : Finset X) :=
  F.filter (fun a => c.proxy s a = none)

def Machine.fuel (c : Machine I X) (s : Tape X I K Y) (F : Finset X) :=
  (c.available s F).card + s.book.groups F

def Tape.demand (s : Tape X I K Y) (m : Y → ℕ) := m s.child + s.listed.card

def Machine.credit (c : Machine I X) (m : Y → ℕ) (s : Tape X I K Y) (F : Finset X) :=
  s.demand m + (c.available s F).card

def Machine.reserve (c : Machine I X) (s : Tape X I K Y) (F : Finset X)
    (q : Reply I K) :=
  match q with
  | .loss _ => (c.available s F).card
  | .win _ => 0

def Machine.after (c : Machine I X) (s : Tape X I K Y) (F : Finset X)
    (q : Reply I K) :=
  match q with
  | .loss _ => c.fuel s F
  | .win _ => 0

def bonus (q : Reply I K) (n : ℕ) :=
  match q with
  | .loss _ => 0
  | .win _ => n

structure Limit (c : Machine I X) (m : Y → ℕ)
    (s : Tape X I K Y) (F : Finset X) (p : Notice X I K Y) (n : ℕ) : Prop where
  demand : p.next.demand m + c.reserve p.next F p.reply ≤
    c.credit m s F + bonus p.reply 1
  visits : p.visits + c.after p.next F p.reply ≤
    c.fuel s F + n + bonus p.reply F.card

structure Rich (c : Machine I X) (φ : I → I) (s : Tape X I K Y)
    (F : Finset X) (R : Finset I) : Prop where
  active : F ⊆ s.book.used
  cover : ∀ i ∈ R, i ∈ c.H → c.ord (c.base i) ∈ F ∧ c.ord (φ i) ∈ F

theorem Rich.sub (a : Rich c φ s₀ F R) (v : V ⊆ R) : Rich c φ s₀ F V :=
  ⟨a.active,fun _ t => a.cover _ (v t)⟩

theorem Rich.stage (a : Rich c φ s₀ F R) (p : Stage s₀ s₁ n₀) :
    Rich c φ s₁ F R := ⟨a.active.trans p.progress.sub,a.cover⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
