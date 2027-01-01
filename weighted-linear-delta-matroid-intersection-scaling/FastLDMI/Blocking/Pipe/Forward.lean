import FastLDMI.Blocking.Pipe.Answer

/-! Returning from the earlier interval. Suppressed later entries are restored in one step, independently of their number. -/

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

def commit [DecidableEq X] (b : Memo X I K) (a : X) : Reply I K → Memo X I K
  | .loss U => b.record a U
  | .win _ => b

def planOf : Reply I K → Option (Plan I K)
  | .loss _ => none
  | .win p => some p

omit [Fintype I] in
theorem commits [DecidableEq X] {r : Reply I K} :
    Persists b₀ (commit b₀ a₁ r) := by
  cases r with
  | loss => exact Persists.link
  | win => exact Persists.refl _

theorem won (h : Guide A S L) (g : Valid A S L b₀)
    (n : Names b₀ a₁ y) (w : Won A S L z y R plan)
    (m : ∀ i ∈ L \ b₀.hold a₁, z i = x i) :
    Won A S L x y (b₀.hold a₁ ∪ R) plan := by
  obtain ⟨p,d,r,_⟩ := g.loop n
  rw [union_comm]
  exact (w.swap.mask h d r m).swap

theorem forward [DecidableEq X] {r : Reply I K} (h : Guide A S L)
    (g : Valid A S L b₀) (n : Names b₀ a₁ y)
    (w : Correct A S L z y R r) (m : ∀ i ∈ L \ b₀.hold a₁, z i = x i) :
    Valid A S L (commit b₀ a₁ r) ∧
    Answer A S L (commit b₀ a₁ r) a₁ x y (b₀.hold a₁ ∪ R) (planOf r) := by
  cases r with
  | loss U =>
    refine ⟨g.record h n w.2,?_,restore h g n w.2 m⟩
    change _ ⊆ (b₀.record a₁ U).hold a₁
    rw [record_hold]
    exact union_subset_union Subset.rfl w.1
  | win p => exact ⟨g,won h g n w m⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
