import FastLDMI.Blocking.Pipe.SealCost

/-! A left endpoint either belongs to its declared seat or is external to the current suffix. -/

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

def Owned (c : Machine I X) (j : Job I X K) :=
  ∀ i ∈ c.H, c.ord i = j.name → i ∈ j.lane.l

def Outside (c : Machine I X) (a : X) :=
  ∀ i ∈ c.H, c.ord i ≠ a

structure Funded (c : Machine I X) (φ : I → I) (s : Tape X I K Y)
    (j : Job I X K) (F : Finset X) (R : Finset I) : Prop extends Rich c φ s F R where
  left : j.name ∈ F
  right : j.peer c ∈ F
  owned : Owned c j

theorem Ready.outside (u : Ready A S L c okay s₀) (n : e ∉ s₀.book.used) :
    Outside c e := fun _ m z => n (z ▸ (u.tracks.ordinary _ (u.diag.later m)).1)

theorem Ready.local (u : Ready A S L c okay s₀)
    (p : c.proxy s₀ a₁ = none) (n : i ∈ L \ S) (e : c.ord i = a₁) :
    i ∈ c.H := by
  by_contra w
  have z := u.shared i (mem_sdiff.mpr ⟨n,w⟩)
  exact Machine.unclaimed.mp p _ z (congrArg s₀.book.key e)

theorem Funded.sub (u : Funded c φ s₀ j₀ F R) (v : V ⊆ R) :
    Funded c φ s₀ j₀ F V := ⟨u.toRich.sub v,u.left,u.right,u.owned⟩

theorem Funded.prior (u : Funded c φ s₀ j₀ F R)
    (a : Admitted A S L c φ s₀ j₀) (v : i ∈ c.H) (z : c.ord i = j₀.name) :
    j₀.lane.j ≤ i := a.lane.prior _ (u.owned _ v z)

theorem Funded.paid (u : Funded c φ s₀ j₀ F R) (a : Admitted A S L c φ s₀ j₀)
    (r : Ready A S L c okay s₀)
    (w : Roof L c.H j₀.lane.x (A j₀.lane.j) R)
    (v : i ∈ c.H) (z : c.ord i = j₀.name) : Arms.Dag.Top R i := by
  have b := r.earlier (r.diag.later v) z
  rw [a.name.2] at b
  apply w.2 _ v b
  exact fun _ _ m => (lt_of_not_ge (fun n => m (r.guide.upper _ _ n))).trans_le (u.prior a v z)

end Memo
end
end FastLDMI.Blocking.Route.Pipe
