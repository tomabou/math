import FastLDMI.Blocking.Pipe.Persist

/-! Appending a confirmed reply to the proof of an already registered name. -/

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
omit [Fintype I]

variable [DecidableEq X]

def record (b : Memo X I K) (a : X) (U : Finset I) := b.link a a U

omit [Field K] in
theorem record_key : (b₀.record a₁ U).key = b₀.key := by
  funext i
  simp [record,link]
  exact Eq.symm

theorem record_hold : (b₀.record a₁ U).hold a₁ = b₀.hold a₁ ∪ U := by
  rw [record,inside (.inl rfl),joined,union_assoc,union_comm U,←union_assoc,union_idempotent]

theorem Valid.record (h : Guide A S L) (g : Valid A S L b₀)
    (v : Names b₀ a₁ y) (w : Bound A S L U x y) :
    Valid A S L (b₀.record a₁ U) := by
  obtain ⟨z,d,_,r⟩ := w
  exact g.link h v v ⟨z,d,r,r⟩

theorem restore (h : Guide A S L) (g : Valid A S L b₀) (v : Names b₀ a₁ y)
    (w : Bound A S L U z y)
    (m : ∀ i ∈ L \ b₀.hold a₁, z i = x i) :
    Bound A S L ((b₀.record a₁ U).hold a₁) x y := by
  rw [record_hold,union_comm]
  obtain ⟨p,d,⟨q,f⟩,r⟩ := w.join h (g.loop v) (g.line v)
  exact ⟨p,d,⟨q,fun i n =>
    (m _ (sdiff_subset_sdiff Subset.rfl subset_union_right n)).symm.trans (f i n)⟩,r⟩

theorem linked (h : Guide A S L) (g : Valid A S L b₀)
    (u : Names b₀ a₁ x) (v : Names b₀ a₂ y)
    (d : Bound A S L U x y) :
    Bound A S L ((b₀.link a₁ a₂ U).hold a₁) x y :=
  (g.link h u v d).known (Persists.link.names u) (Persists.link.names v) joined_key

end Memo
end
end FastLDMI.Blocking.Route.Pipe
