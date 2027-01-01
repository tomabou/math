import FastLDMI.Blocking.Pipe.Ground

/-! Replies are a certified mask on failure, or a deferred plan
on success. Both carry the same set of chargeable positions. -/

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


inductive Reply (I K : Type)
  | loss (U : Finset I)
  | win (plan : Plan I K)

def Correct (A : I → I → K) (S L : Finset I) (x y : I → K)
    (R : Finset I) : Reply I K → Prop
  | .loss U => R ⊆ U ∧ Bound A S L U x y
  | .win plan => Won A S L x y R plan

variable {q₀ : Reply I K} {plan : Plan I K}

theorem Correct.swap (e : Correct A S L x y R q₀) : Correct A S L y x R q₀ := by
  cases q₀ with
  | loss => exact ⟨e.1,e.2.swap⟩
  | win => exact Won.swap e

theorem Correct.diff {c₀ : K} (e : Correct A S L x (y - c₀ • x) R q₀) :
    Correct A S L x y R q₀ := by
  cases q₀ with
  | loss =>
    obtain ⟨h,p,b,g,t⟩ := e
    exact ⟨h,p,b,g,g.mix t⟩
  | win => exact Won.diff e

theorem Correct.down (e : Correct A S L x y R q₀) (n : W ⊆ R) :
    Correct A S L x y W q₀ := by
  cases q₀ with
  | loss => exact ⟨n.trans e.1,e.2⟩
  | win => exact Won.down e n

theorem Correct.lower (h : Guide A S L) (m : Prefix A S L H)
    (x₀ : Blank (L \ H) x) (y₀ : Blank (L \ H) y)
    (e : Correct A S H x y R q₀) (n : R ⊆ H) :
    Correct A S L x y R q₀ := by
  cases q₀ with
  | loss => exact ⟨e.1,m.certified x₀ y₀ e.2⟩
  | win => exact Won.earlier h m x₀ y₀ e n

theorem Correct.lost (e : Correct A S L x y R (.loss U))
    (a : Signal L x) (b : Signal L y) : Bond A S L R x y :=
  ⟨a,b,U,e.1,e.2⟩

theorem ground_win (a : i ∈ S) (b : j ∈ S) (c : i ≠ j)
    (k : Best A S S {i,j} x y) : Won A S S x y ∅ (.base i j) :=
  ⟨.base a b c,fun _ _ _ => ⟨_,.base,k,fun _ _ _ u => (notMem_empty _ u).elim⟩⟩

end
end FastLDMI.Blocking.Route.Pipe
