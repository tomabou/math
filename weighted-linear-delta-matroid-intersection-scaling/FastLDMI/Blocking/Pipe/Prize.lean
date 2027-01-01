import FastLDMI.Blocking.Pipe.Deflate

/-! Successful comparisons carry an amortization certificate.
Positions in the certificate cannot be charged again. -/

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


structure Prize (A : I → I → K) (S L : Finset I) (x y : I → K)
    (P R : Finset I) : Prop where
  best : Best A S L P x y
  dead : ∀ D, Dual A S P x y D → ∀ i ∈ R, ¬Live A D S L P i

theorem Prize.down (a : Prize A S L x y P R) (r : T ⊆ R) :
    Prize A S L x y P T :=
  ⟨a.best,fun d u i m => a.dead d u i (r m)⟩

theorem Prize.terminal (a : Prize A S L x y P R) (o : Tri A)
    (b : Dye A S L U p) (r : Along (L \ U) p x) :
    Prize A S L x y P (R ∪ U) := by
  refine ⟨a.best,fun D d i m v => ?_⟩
  exact (mem_union.mp m).elim (fun n => a.dead D d i n v)
    (b.consumed o a.best d r v)

theorem Prize.slide (h : Guide A S L) (a : Dye A S L U p)
    (r : Along (L \ U) p x) (s : Along (L \ U) p z)
    (g : ∀ i ∈ L \ U, y i = w i)
    (q : Prize A S L x y P R) (b : Best A S L Q z w) (e : Q \ U = P \ U) :
    Prize A S L z w Q (R ∪ U) := by
  obtain ⟨D,d⟩ := q.best.2.1.dual h.upper
  apply Prize.terminal _ h.upper a s
  refine ⟨b,?_⟩
  intro Z k i m l
  exact q.dead D d i m (a.slide h.upper b k s q.best.2.1 d r e
    (fun _ v => (g _ v).symm) l)

theorem Prize.change (h : Guide A S L) (a : Dye A S L U p)
    (r : Along (L \ U) p x) (g : ∀ i ∈ L \ U, y i = w i)
    (q : Prize A S L x y P R) :
    Prize A S L x w P (R ∪ U) :=
  q.slide h a r r g (a.preserve h r g q.best) rfl

theorem Prize.replace (h : Guide A S L) (a : Dye A S L U p)
    (r : Along (L \ U) p x) (v : Signal L x)
    (s : Along (L \ U) p z) (m : Signal L z)
    (g : ∀ i ∈ L \ U, y i = w i)
    (k : Path A S U z T) (q : Prize A S L x y P R) :
    Prize A S L z w (P \ U ∪ T) (R ∪ U) := by
  apply q.slide h a r s g (a.replace h r v s m g k q.best)
  rw [union_sdiff_distrib,sdiff_eq_empty_iff_subset.mpr (k.sub h.upper),union_empty,
    Finset.sdiff_idem]

theorem Prize.project (h : Guide A S L) (a : Dye A S L U p) (u : Blank U p)
    (r : Along (L \ U) p x) (v : Signal L x)
    (q : Prize A S L x y P R) :
    Prize A S L p y (P \ U) (R ∪ U) :=
  q.slide h a r (Along.refl ..) (fun _ _ => rfl)
    (a.compress h u r v q.best) (by rw [Finset.sdiff_idem])

end
end FastLDMI.Blocking.Route.Pipe
