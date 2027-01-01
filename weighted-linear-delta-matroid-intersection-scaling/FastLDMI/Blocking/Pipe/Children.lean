import FastLDMI.Blocking.Pipe.Job

/-! The right representative for the second visit can be computed from the left visit's provisional tree. Its larger proof envelope comes from the first actual loss. -/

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
omit [Fintype I]

def Job.first (j : Job I X K) (A : I → I → K) (T : Finset I) (c : Machine I X)
    (φ ψ : I → I) (s : Tape X I K Y) (k : I) (t : Lane.Tree I) : Job I X K :=
  let en := Lane.envelope A j.lane φ k j.right (fiber T ψ k)
  let a := if A j.lane.j k = 0 then
      if j.lane.j ≤ φ k then c.ord (φ k) else j.peer c
    else s.spare.headD j.name
  ⟨Lane.first T φ A j.lane k,a,en.1,en.2,t⟩

def Job.load (j : Job I X K) (A : I → I → K) (s : Tape X I K Y) (k : I) :
    Tape X I K Y :=
  if A j.lane.j k = 0 then s else
    s.write (s.spare.headD j.name) s.spare.tail
      (later (A j.lane.j) j.lane.screen k) false

def Job.second (j : Job I X K) (A : I → I → K) (c : Machine I X)
    (k : I) (T W : Finset I) (t : Lane.Tree I) : Job I X K :=
  ⟨Lane.second A j.lane k T,
    if A j.lane.j k = 0 then j.name else j.peer c,
    if A j.lane.j k = 0 then j.left else j.right,W,t⟩

theorem Job.seats :
    (j₀.first A T c φ ψ s₀ k t₀).result T φ =
      (Lane.first T φ A j₀.lane k).Seats ∪ cluster T φ t₀.visited := rfl

theorem Job.units (v : j₀.tree = .fork k t₁ t₂) :
    Memo.units j₀.tree = Memo.units t₁ + Memo.units t₂ + 2 := by
  rw [v]
  simp only [Memo.units,Lane.Tree.splits]
  omega

end Memo
end
end FastLDMI.Blocking.Route.Pipe
