import FastLDMI.Blocking.Pipe.Shading

/-! A palette that has already committed more comparisons can certify each earlier provisional name. -/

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

theorem Palette.cross (h : Guide A S L) (a : Palette A S L ψ)
    (m : i ∈ L \ S) (n : j ∈ fiber (L \ S) ψ i) :
    Bond A S L (fiber (L \ S) ψ i) (A j) (A i) :=
  (a.entry h m).named h n

theorem Shadows.cross (h : Guide A S L) (a : Palette A S L ψ)
    (v : Shadows (L \ S) φ ψ) (m : i ∈ L \ S)
    (n : j ∈ fiber (L \ S) φ i) :
    Bond A S L (fiber (L \ S) φ i) (A j) (A i) :=
  (a.cross h m (v.sub m n)).sub (v.sub m)

theorem Shadows.entry (h : Guide A S L) (a : Palette A S L ψ)
    (v : Shadows (L \ S) φ ψ) (g : Scheme (L \ S) H φ B) (m : i ∈ L \ S) :
    Bond A S L (fiber (L \ S) φ i) (A (φ i)) (A i) :=
  v.cross h a m ((g.root m).1)

theorem Bond.loop (h : Guide A S L) (a : Bond A S L U x y) :
    Bond A S L U x x :=
  (a.join h a.swap).sub subset_union_left

theorem Bond.push (h : Guide A S L) (a : Bond A S L U x y)
    (m : i ∈ U) : Bond A S L U (A i) (A i) :=
  (a.named h m).loop h

theorem Bond.endpoint (h : Guide A S L) (a : Bond A S L U x y)
    (m : i ∈ U) (n : j ∈ U) : Bond A S L U (A i) (A j) :=
  ((a.named h m).join h (a.named h n).swap).sub subset_union_left

end
end FastLDMI.Blocking.Route.Pipe
