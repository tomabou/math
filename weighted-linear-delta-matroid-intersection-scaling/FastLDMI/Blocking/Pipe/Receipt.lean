import FastLDMI.Blocking.Pipe.Envelope

/-! An actual charge matters for both outcomes. A provisional obligation is required only in the failure branch. -/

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

variable {r₀ r₁ r₂ : Reply I K} {π₀ : Plan I K}

structure Receipt (A : I → I → K) (S L : Finset I) (x y : I → K)
    (R U : Finset I) (r : Reply I K) : Prop where
  correct : Correct A S L x y R r
  includes : ∀ W, r = .loss W → U ⊆ W

theorem Receipt.swap (p : Receipt A S L x y R U r₀) :
    Receipt A S L y x R U r₀ := ⟨p.correct.swap,p.includes⟩

theorem Receipt.down (p : Receipt A S L x y R U r₀)
    (u : W ⊆ R) (v : T ⊆ U) : Receipt A S L x y W T r₀ :=
  ⟨p.correct.down u,fun _ e => v.trans (p.includes _ e)⟩

def target (L V : Finset I) (z : I → K) : Reply I K → Reply I K
  | .loss W => .loss W
  | .win p => .win (.put V L z p)

theorem Receipt.target (h : Guide A S L) (p : Receipt A S L x y R U r₀)
    (v : k ∈ U) (b : Bound A S L V (A k) x)
    (q : Signal L x) (n : k ∈ L \ S) :
    Correct A S L (A k) y R (Pipe.target L V (A k) r₀) := by
  cases r₀ with
  | loss W => exact ⟨p.correct.1,p.correct.2.member (p.includes _ rfl v)⟩
  | win t =>
    obtain ⟨_,d,g,e⟩ := b
    exact (Won.put h d e q g (h.field _ n) (fun _ _ => rfl) p.correct).down subset_union_left

def cover (T : Finset I) (ψ : I → I) (U V : Finset I) : Reply I K → Reply I K
  | .loss W => .loss (cluster T ψ (U ∪ W ∪ V))
  | .win p => .win p

end
end FastLDMI.Blocking.Route.Pipe
