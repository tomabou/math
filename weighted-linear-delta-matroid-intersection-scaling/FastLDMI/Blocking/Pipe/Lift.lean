import FastLDMI.Blocking.Pipe.Crop

/-! Certificates compiled by an earlier block can be used verbatim
inside later blocks. Only the path mask remembers the local row set. -/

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

variable {cl : I → Finset I} {plan : Plan I K}

omit [Fintype I] in
theorem Expansion.rise (h : Guide A S L) (m : Prefix A S L H)
    (f : Expansion A S (crop cl H) plan P) (a : Fits A S H plan) :
    P ⊆ H ∧ Expansion A S cl plan P := by
  induction f with
  | @base i j =>
    cases a with
    | base i₀ j₀ e =>
      exact ⟨insert_subset (m.start i₀) (singleton_subset_iff.mpr (m.start j₀)),
        .base⟩
  | @add i plan P k n ih =>
    cases a with
    | add i₀ b =>
      obtain ⟨t,u⟩ := ih b
      exact ⟨insert_subset (mem_sdiff.mp i₀).1 t,.add u n⟩
  | @put U W x plan P T k q ih =>
    cases a with
    | put r v b =>
      obtain ⟨t,u⟩ := ih b
      have j := (q.sub h.upper).trans (inter_subset_right.trans v)
      refine ⟨union_subset (sdiff_subset.trans t) j,?_⟩
      have l : P \ whole (crop cl H) U = P \ whole cl U := by
        rw [whole_crop]
        ext i
        exact ⟨fun z => mem_sdiff.mpr ⟨(mem_sdiff.mp z).1,
          fun e => (mem_sdiff.mp z).2 (mem_inter.mpr ⟨e,t (mem_sdiff.mp z).1⟩)⟩,
          fun z => mem_sdiff.mpr ⟨(mem_sdiff.mp z).1,
            fun e => (mem_sdiff.mp z).2 (mem_inter.mp e).1⟩⟩
      rw [l]
      rw [whole_crop,inter_assoc,inter_eq_right.mpr v] at q
      exact .put u q

theorem Won.earlier (h : Guide A S L) (m : Prefix A S L H)
    (x₀ : Blank (L \ H) x) (y₀ : Blank (L \ H) y)
    (b : Won A S H x y R plan) (u : R ⊆ H) :
    Won A S L x y R plan := by
  refine ⟨b.fits.rise m,?_⟩
  intro cl d k
  obtain ⟨P,f,q⟩ := b.actual _ (d.crop h m) k.crop
  exact ⟨P,(f.rise h m b.fits).2,m.prize h.upper x₀ y₀ q u⟩

end
end FastLDMI.Blocking.Route.Pipe
