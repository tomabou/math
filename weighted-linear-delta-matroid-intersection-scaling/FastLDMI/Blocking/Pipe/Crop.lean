import FastLDMI.Blocking.Pipe.Actions

/-! A final partition on the whole row set restricts to a valid
partition of every predecessor-closed prefix. -/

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

def crop (cl : I → Finset I) (H : Finset I) (i : I) := cl i ∩ H

variable {cl : I → Finset I} {plan : Plan I K}

omit [Fintype I]

theorem Dye.crop (h : Guide A S L) (m : Prefix A S L H)
    (a : Dye A S L U p) (e : (U ∩ H).Nonempty) :
    Dye A S H (U ∩ H) p := by
  have n : U ∩ H ⊆ H \ S := fun _ t => mem_sdiff.mpr
    ⟨(mem_inter.mp t).2,(mem_sdiff.mp (a.sub (mem_inter.mp t).1)).2⟩
  have l : H \ (U ∩ H) ⊆ L \ U := by
    intro i t
    obtain ⟨s,u⟩ := mem_sdiff.mp t
    exact mem_sdiff.mpr ⟨m.sub s,fun k => u (mem_inter.mpr ⟨k,s⟩)⟩
  refine ⟨n,?_,fun i u => (a.one _ (mem_inter.mp u).1).sub l⟩
  obtain ⟨i,w,v⟩ := (m.shrink h).earlier n e
  exact ((a.one i (mem_inter.mp w).1).sub l).lit v

theorem Partition.crop (h : Guide A S L) (m : Prefix A S L H)
    (d : Partition A S L cl) : Partition A S H (crop cl H) := by
  have e := sdiff_subset_sdiff m.sub (Subset.rfl (s:=S))
  constructor
  · intro i v
    exact mem_inter.mpr ⟨d.own i (e v),(mem_sdiff.mp v).1⟩
  · intro i v
    obtain ⟨p,a⟩ := d.rank i (e v)
    exact ⟨p,a.crop h m ⟨i,mem_inter.mpr ⟨d.own i (e v),(mem_sdiff.mp v).1⟩⟩⟩
  intro i v j w
  unfold Pipe.crop
  rw [d.same _ (e v) j (mem_inter.mp w).1]

theorem whole_crop :
    whole (crop cl H) U = whole cl U ∩ H := by
  ext i
  simp only [whole,crop,mem_biUnion,mem_inter]
  exact ⟨fun ⟨j,x,y,z⟩ => ⟨⟨j,x,y⟩,z⟩,fun ⟨⟨j,x,y⟩,z⟩ => ⟨j,x,y,z⟩⟩

omit [Field K] in
theorem Covers.crop (g : Covers cl plan) : Covers (crop cl H) plan := by
  induction plan with
  | base => trivial
  | add _ _ ih => exact ih g
  | put U H x plan ih =>
    exact ⟨fun i k j l => by rw [Pipe.crop,Pipe.crop,g.1 i k j l],ih g.2⟩

theorem Fits.rise (m : Prefix A S L H) (b : Fits A S H plan) :
    Fits A S L plan := by
  induction b with
  | base i j k => exact .base i j k
  | add q a ih => exact .add (sdiff_subset_sdiff m.sub Subset.rfl q) ih
  | put d v _ ih => exact .put (m.rise d) (v.trans m.sub) ih

end
end FastLDMI.Blocking.Route.Pipe
