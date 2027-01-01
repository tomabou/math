import FastLDMI.Blocking.Pipe.Coarse

/-! The accepted prefix is processed once more to merge all
reservations into a common partition for recovery. -/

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


variable {plan : Plan I K}

def finish (T : Finset I) : Plan I K → (I → I) → I → I
  | .base _ _, φ => φ
  | .add _ q, φ => finish T q φ
  | .put U _ _ q, φ => let ψ := finish T q φ; repaint (cluster T ψ U) ψ

omit [Fintype I] in
theorem Coarse.covers (a : Coarse (L \ S) φ ψ) (e : Fits A S L plan)
    (g : Covers (fiber (L \ S) φ) plan) :
    Covers (fiber (L \ S) ψ) plan := by
  induction e with
  | base => trivial
  | add _ _ ih => exact ih g
  | put t _ _ ih => exact ⟨a.grouped t.sub g.1,ih g.2⟩

omit [Fintype I] in
theorem finish_valid (h : Guide A S L) (p : Palette A S L φ) (e : Fits A S L plan) :
    Palette A S L (finish (L \ S) plan φ) ∧
    Coarse (L \ S) φ (finish (L \ S) plan φ) ∧
    Covers (fiber (L \ S) (finish (L \ S) plan φ)) plan := by
  induction e with
  | base => exact ⟨p,.refl,trivial⟩
  | add _ _ ih => exact ih
  | put d _ t ih =>
    obtain ⟨q,a,c⟩ := ih
    exact ⟨q.merge h d,a.trans (recolored _ _ _),rejoined d.sub,(recolored _ _ _).covers t c⟩

theorem Won.solution (h : Guide A S L) (p : Palette A S L φ)
    (u : Won A S L x y R plan) :
    ∃ P, ∃ n ≤ P.card, Decode A S (fiber (L \ S) (finish (L \ S) plan φ)) plan ∅ P n ∧
      Prize A S L x y P R := by
  obtain ⟨q,_,k⟩ := finish_valid h p u.fits
  exact u.decode h q.partition k

end
end FastLDMI.Blocking.Route.Pipe
