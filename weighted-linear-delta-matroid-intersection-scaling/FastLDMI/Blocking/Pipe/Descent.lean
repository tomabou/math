import FastLDMI.Blocking.Pipe.Depth

/-! Both the recursive call and the resumed scan have strictly smaller maximum eligible suffix row. -/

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

namespace Deck
variable {δ : Deck I X}

variable {Y : Type} {y₀ y₁ y₂ : Y} {okay : Y → Prop} {reply : Reply I K}

variable {step : Child X Y I K} [DecidableEq K]
    {t₀ t₁ t₂ : Lane.Tree I}
omit [Fintype I]

def Below (δ : Deck I X) (b : Memo X I K) (x : I → K) (n : ℕ) :=
  ∀ i ∈ δ.missing b x, δ.row.key i < n

theorem child (w : Sound A S L δ b₀) (m : i ∈ δ.H) :
    δ.Below b₀ (δ.value b₀ i) (δ.row.key i) := by
  intro j t
  obtain ⟨n,e,_⟩ := unmet.mp t
  exact δ.row.increasing (w.before m _ n e)

theorem again (w : Sound A S L δ b₀) (z : δ.scan b₀ x = some i)
    (u : Persists b₀ b₁) (e : b₁.key (δ.ord i) = b₁.key δ.anchor) :
    δ.Below b₁ x (δ.row.key i) := by
  intro j t
  obtain ⟨n,v,r⟩ := unmet.mp t
  have h : b₀.key (δ.ord j) ≠ b₀.key δ.anchor :=
    fun y => r (u.group _ (w.names.ordinary _ (w.diag.later n)).1 _ w.ready.1 y)
  have l := (scan_some z).2.2.2 _ (unmet.mpr ⟨n,v,h⟩)
  exact δ.row.increasing (lt_of_le_of_ne l fun q => r (q.symm ▸ e))

theorem ceiling (δ : Deck I X) (b : Memo X I K) (x : I → K) :
    ∃ n, δ.Below b x n := by
  refine ⟨δ.H.sup δ.row.key + 1,?_⟩
  intro i m
  exact Nat.lt_succ_of_le (le_sup (f:=δ.row.key) (unmet.mp m).1)

end Deck
end Memo
end
end FastLDMI.Blocking.Route.Pipe
