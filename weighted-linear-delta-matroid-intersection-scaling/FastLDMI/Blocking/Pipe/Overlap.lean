import FastLDMI.Blocking.Pipe.Obligation

/-! Debts from distinct comparison nodes transfer through a common pivot name. -/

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

omit [Fintype I]

theorem Bond.reached (h : Guide A S L) (a : Bond A S L U x y)
    (m : i ∈ U) : Bond A S L U x (A i) := (a.swap.named h m).swap

theorem Bond.overlap (h : Guide A S L) (a : Bond A S L U x y)
    (b : Bond A S L V z w) (m : i ∈ U) (n : i ∈ V) :
    Bond A S L (U ∪ V) x y := by
  have r := (a.reached h m).join h (b.push h n)
  exact (r.join h (a.named h m)).sub subset_union_left

theorem Bond.extend (h : Guide A S L) (a : Bond A S L U x y)
    (b : Bond A S L V z w) (m : i ∈ U) (n : i ∈ V)
    (e : W ⊆ U ∪ V) :
    Bond A S L W x y := (a.overlap h b m n).sub e

theorem Bond.same_outside (a : Bond A S L U x y) (m : Signal L z)
    (s : V ⊆ U) (q : ∀ i ∈ L \ V, x i = z i) :
    Bond A S L U z y :=
  (a.swap.restore m (fun i n => q i (sdiff_subset_sdiff Subset.rfl s n))).swap

end
end FastLDMI.Blocking.Route.Pipe
