import FastLDMI.Blocking.Pipe.Ordinary

/-! Initial register. Numerical rows and initial fiber masks are represented by their shared source table and the index, so each later mask query tests membership by one ordinary label comparison. -/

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

variable {ord : I → X} {plan : Plan I K} {ans : Option (Plan I K)}

def seed (X : Type) (A : I → I → K) (T : Finset I) (φ : I → I) :
    Memo (I ⊕ X) I K where
  used := T.map .inl
  val := Sum.elim A (fun _ => 0)
  key := Sum.map φ id
  mask := Sum.elim (fiber T φ) (fun _ => ∅)

theorem seed_mem {a : I ⊕ X} : a ∈ (seed X A T φ).used ↔
    ∃ i ∈ T, Sum.inl i = a := mem_map

theorem seed_tracks (s : Scheme T H φ A) : Tracks A T φ Sum.inl (seed X A T φ) := by
  refine ⟨fun _ n => ⟨seed_mem.mpr ⟨_,n,rfl⟩,rfl⟩,?_,?_⟩
  · intro i m
    exact in_fiber.mpr ⟨m,(s.roots _ m).2.1.symm⟩
  intro i m
  exact congrArg Sum.inl (s.roots _ m).2.1.symm

theorem seed_valid (h : Guide A S L) (p : Palette A S L φ) :
    Valid A S L (seed X A (L \ S) φ) := by
  constructor
  · intro i m
    obtain ⟨j,n,rfl⟩ := seed_mem.mp m
    exact seed_mem.mpr ⟨_,p.root n,rfl⟩
  · intro i m
    obtain ⟨j,n,rfl⟩ := seed_mem.mp m
    exact h.field _ n
  intro i m j n e
  obtain ⟨k,v,rfl⟩ := seed_mem.mp m
  obtain ⟨l,w,rfl⟩ := seed_mem.mp n
  have u : φ k = φ l := Sum.inl.inj e
  obtain ⟨z,d⟩ := p.valid k v
  change Bound _ _ _ (fiber (L \ S) φ (φ k)) (A k) (A l)
  rw [fiber_same (p.fixed v)]
  exact ⟨_,d,d.one _ (self_fiber v),d.one _ (in_fiber.mpr ⟨w,u.symm⟩)⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
