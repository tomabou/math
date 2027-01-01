import FastLDMI.Blocking.Pipe.Coarsen

/-! A successful test emits a list of scalar choices and path reservations.
The final partition needed by the decoder is an argument, so the test
may emit this list before lower blocks finish merging their colors. -/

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

inductive Plan (I K : Type)
  | base (i j : I)
  | add (i : I) (inside : Plan I K)
  | put (U H : Finset I) (x : I → K) (inside : Plan I K)

variable {cl : I → Finset I} {a b : Plan I K}

inductive Fits (A : I → I → K) (S L : Finset I) : Plan I K → Prop
  | base {i j} : i ∈ S → j ∈ S → i ≠ j → Fits A S L (.base i j)
  | add {i a} : i ∈ L \ S → Fits A S L a → Fits A S L (.add i a)
  | put {U H p x a} : Dye A S L U p → H ⊆ L → Fits A S L a → Fits A S L (.put U H x a)

def Covers (cl : I → Finset I) : Plan I K → Prop
  | .base _ _ => True
  | .add _ a => Covers cl a
  | .put U _ _ a => Grouped cl U ∧ Covers cl a

inductive Expansion (A : I → I → K) (S : Finset I) (cl : I → Finset I) :
    Plan I K → Finset I → Prop
  | base {i j} : Expansion A S cl (.base i j) {i,j}
  | add {i a P} : Expansion A S cl a P → i ∉ P → Expansion A S cl (.add i a) (insert i P)
  | put {U H x a P T} : Expansion A S cl a P → Path A S (whole cl U ∩ H) x T →
      Expansion A S cl (.put U H x a) (P \ whole cl U ∪ T)

/-- Correct even if every reservation is decoded only after all
later mergers in this period. -/
structure Won (A : I → I → K) (S L : Finset I) (x y : I → K)
    (R : Finset I) (a : Plan I K) : Prop where
  fits : Fits A S L a
  actual : ∀ cl, Partition A S L cl → Covers cl a →
    ∃ P, Expansion A S cl a P ∧ Prize A S L x y P R

theorem Won.down (u : Won A S L x y R a) (m : T ⊆ R) :
    Won A S L x y T a := by
  refine ⟨u.fits,?_⟩
  intro cl d q
  obtain ⟨P,v,b⟩ := u.actual cl d q
  exact ⟨P,v,b.down m⟩

theorem Won.swap (u : Won A S L x y R a) :
    Won A S L y x R a := by
  refine ⟨u.fits,?_⟩
  intro cl d q
  obtain ⟨P,v,b⟩ := u.actual cl d q
  exact ⟨P,v,b.swap⟩

theorem Won.diff {r : K} (u : Won A S L x (y - r • x) R a) :
    Won A S L x y R a := by
  refine ⟨u.fits,?_⟩
  intro cl d q
  obtain ⟨P,v,b⟩ := u.actual cl d q
  exact ⟨P,v,b.diff⟩

end
end FastLDMI.Blocking.Route.Pipe
