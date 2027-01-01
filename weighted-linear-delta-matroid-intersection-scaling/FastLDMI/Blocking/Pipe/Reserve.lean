import FastLDMI.Blocking.Pipe.Groups

/-! Unspent ordinary tickets are exactly the named positions with no earlier proxy yet available. -/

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
omit [Fintype I]
variable {F G : Finset X}

def unspent (d : Arms.Dag.Order X) (ord : I → X) (Z : Finset X)
    (b : Memo X I K) (U : Finset I) : Finset I :=
  U.filter fun i => find d Z b (ord i) = none

theorem spendable : i ∈ unspent d ord Z b₀ U ↔
    i ∈ U ∧ ∀ a ∈ Z, b₀.key a ≠ b₀.key (ord i) := by
  rw [unspent,mem_filter]
  refine ⟨fun p => ⟨p.1,find_empty p.2⟩,fun p => ⟨p.1,?_⟩⟩
  have e := d.peak_max (Z.filter fun c => b₀.key c = b₀.key (ord i))
  unfold find
  cases z : d.peak (Z.filter fun c => b₀.key c = b₀.key (ord i)) with
  | none => rfl
  | some a =>
    rw [z] at e
    obtain ⟨m,n⟩ := mem_filter.mp e.1
    exact (p.2 _ m n).elim

theorem saves (p : Persists b₀ b₁) (q : Z ⊆ G) (s : Z ⊆ b₀.used)
    (r : ∀ i ∈ U, ord i ∈ b₀.used) :
    unspent d ord G b₁ U ⊆ unspent d ord Z b₀ U := by
  intro i m
  obtain ⟨v,e⟩ := spendable.mp m
  exact spendable.mpr ⟨v,fun a n f => e a (q n) (p.group _ (s n) _ (r i v) f)⟩

theorem erase_reserve :
    unspent d ord Z b₀ (U.erase i) = (unspent d ord Z b₀ U).erase i := by
  ext j
  simp [spendable,and_assoc]

end Memo
end
end FastLDMI.Blocking.Route.Pipe
