import FastLDMI.Blocking.Pipe.OweAsk

/-! Committing a reply may collapse more palette classes than the suffix pass predicted. -/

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

theorem Shadows.confirm (g : Scheme T H φ B) (v : Shadows T φ ψ)
    (a : Full T φ U) (u : U ⊆ W) :
    Shadows T (repaint U φ) (repaint (cluster T ψ W) ψ) := by
  have z : Shadows T ψ (repaint (cluster T ψ W) ψ) :=
    (cluster_full (T:=T) (φ:=ψ) (U:=W)).merges
  refine (v.chain z).same g a ?_
  intro i m j n
  have c : U ⊆ cluster T ψ W := by
    intro k e
    rw [cluster_eq];exact mem_biUnion.mpr ⟨k,u e,self_fiber (a.1 e)⟩
  exact repaint_eq (c m) (c n)

namespace Lane

variable [DecidableEq K] {t₀ : Tree I}

theorem Ask.confirm (h : Guide A S L) (g : Scheme (L \ S) H φ A)
    (a : Palette A S L ψ) (v : Shadows (L \ S) φ ψ)
    (p : Ask o (L \ S) H φ A x y t₀ U) (d : Bound A S L R x y) :
    ∃ W, R ∪ U ⊆ W ∧ Bound A S L W x y ∧
      Palette A S L (repaint (cluster (L \ S) ψ W) ψ) ∧
      Shadows (L \ S) (repaint U φ) (repaint (cluster (L \ S) ψ W) ψ) := by
  obtain ⟨W,k,t⟩ := p.paid h g a v d
  exact ⟨W,k,t,(by obtain ⟨q,z,_⟩ := t;exact a.merge h z),v.confirm g (p.full g) (subset_union_right.trans k)⟩

end Lane

end
end FastLDMI.Blocking.Route.Pipe
