import FastLDMI.Blocking.Pipe.Cluster

/-! Palette maintenance after an arbitrary verified failure. -/

namespace FastLDMI.Blocking.Route.Pipe
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k b s t q : I}
variable {D : I → I → K}
variable {B : I → I → K} {u v : I → K}
variable {T H R E V M N : Finset I} {f g p r c d : I → K}

variable {φ ψ : I → I}


omit [Fintype I]

namespace Palette

variable (a : Palette A S L φ)
include a

theorem union_rank (h : Guide A S L) (d : Dye A S L U p) :
    ∃ q, Dye A S L (cluster (L \ S) φ U) q := by
  have e (V : Finset I) (m : V ⊆ U) :
      ∃ q, Dye A S L (U ∪ V.biUnion (fiber (L \ S) φ)) q := by
    induction V using Finset.induction_on with
    | empty => simpa using (show ∃ q, Dye A S L U q from ⟨p,d⟩)
    | @insert i T _ ih =>
      obtain ⟨q,b⟩ := ih ((subset_insert ..).trans m)
      have y := m (mem_insert_self i T)
      obtain ⟨r,f⟩ := a.valid _ (d.sub y)
      obtain ⟨g,v⟩ := b.overlap h f (mem_union_left _ y) (self_fiber (d.sub y))
      rw [biUnion_insert,union_left_comm,union_comm (fiber _ _ _)]
      exact ⟨g,v⟩
  have f := e U Subset.rfl
  rw [←cluster_eq,union_eq_right.mpr (clustered d.sub)] at f
  exact f

theorem repaint_fiber_in (m : i ∈ (cluster (L \ S) φ U)) :
    fiber (L \ S) (repaint (cluster (L \ S) φ U) φ) i =
      (cluster (L \ S) φ U) := by
  ext j
  rw [in_fiber]
  constructor
  · rintro ⟨b,k⟩
    exact by_contra (fun n => a.out b n (k.symm ▸ repaint_at m))
  exact fun n => ⟨cluster_sub n,repaint_eq n m⟩

theorem repaint_fiber_out (v : i ∈ L \ S) (m : i ∉ (cluster (L \ S) φ U)) :
    fiber (L \ S) (repaint (cluster (L \ S) φ U) φ) i =
      fiber (L \ S) φ i := by
  ext j
  rw [in_fiber,in_fiber]
  refine ⟨fun ⟨n,e⟩ => ⟨n,?_⟩,fun ⟨n,e⟩ => ⟨n,?_⟩⟩
  · have q : j ∉ (cluster (L \ S) φ U) := fun y => a.out v m (e ▸ repaint_at y)
    simpa only [repaint,if_neg q,if_neg m] using e
  have q : j ∉ (cluster (L \ S) φ U) :=
    fun y => m (in_cluster.mpr ⟨v,e ▸ (in_cluster.mp y).2⟩)
  simp only [repaint,if_neg q,if_neg m,e]

theorem merge (h : Guide A S L) (d : Dye A S L U p) :
    Palette A S L (repaint (cluster (L \ S) φ U) φ) := by
  constructor
  · intro i v
    by_cases q : i ∈ (cluster (L \ S) φ U)
    · rw [a.repaint_fiber_in q]
      exact repaint_at q
    rw [a.repaint_fiber_out v q,repaint,if_neg q]
    exact a.first _ v
  · intro i v
    by_cases q : i ∈ (cluster (L \ S) φ U)
    · exact repaint_le q
    rw [repaint,if_neg q]
    exact a.low _ v
  intro i v
  by_cases q : i ∈ (cluster (L \ S) φ U)
  · rw [a.repaint_fiber_in q]
    exact a.union_rank h d
  rw [a.repaint_fiber_out v q]
  exact a.valid _ v

end Palette

end
end FastLDMI.Blocking.Route.Pipe
