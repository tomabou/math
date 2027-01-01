import FastLDMI.Blocking.Pipe.Space

/-! State changes that leave the reserve of inactive names untouched, including a confirmed DFS pass. -/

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
omit [Fintype I]

def Tape.transfer (s : Tape X I K Y) (b : Memo X I K) (y : Y) : Tape X I K Y :=
  {s with book := b, child := y}

theorem Ready.transfer (u : Ready A S L c okay s₀) (v : Valid A S L b₀)
    (p : Persists s₀.book b₀) (f : b₀.used = s₀.book.used) (g : okay y₀) :
    Ready A S L c okay (s₀.transfer b₀ y₀) ∧ Stage s₀ (s₀.transfer b₀ y₀) 0 :=
  ⟨⟨u.guide,u.diag,v,u.tracks.mono p u.diag,u.known.mono p,u.shared,
    fun i m => by change i ∉ b₀.used;rw [f];exact u.free i m,u.disjoint,g⟩,
    p,Subset.rfl,le_rfl⟩

def Tape.attach (s : Tape X I K Y) (a b : X) (U : Finset I) : Tape X I K Y :=
  s.transfer (s.book.link a b U) s.child

theorem Ready.attach (u : Ready A S L c okay s₀) (l : Names s₀.book a₁ x)
    (r : Names s₀.book a₂ y) (d : Bound A S L U x y) :
    Ready A S L c okay (s₀.attach a₁ a₂ U) ∧ Stage s₀ (s₀.attach a₁ a₂ U) 0 :=
  u.transfer (u.valid.link u.guide l r d) Persists.link rfl u.good

variable [DecidableEq K] {δ : Deck I X}

theorem Deck.Walk.same (p : Deck.Walk δ L step b₀ y₀ tag x b₁ y₁ ans R tr) :
    b₁.used = b₀.used := by
  induction p with
  | @done b s t x u r R z p =>
    cases r <;> rfl
  | win _ _ ih => exact ih
  | loss _ _ _ ih jh => exact jh.trans ih

end Memo
end
end FastLDMI.Blocking.Route.Pipe
