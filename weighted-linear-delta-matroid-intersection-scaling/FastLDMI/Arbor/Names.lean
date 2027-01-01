import FastLDMI.Arbor.Branch

/-! # Names of nonempty components -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arbor
open Polar Bundle
noncomputable section
variable {V K U : Type} [Field K] [DecidableEq V] [Fintype V]
  [Fintype U] [DecidableEq U]
  {P : Input V K} {C : V → Prop} {h i j : V}
  {L : Matrix V V K} {e : U → V} {x : Bed V K}

abbrev Names (m : U → V) := ↥(univ.image m)
def name (m : U → V) (i : U) : Names m := ⟨m i,mem_image_of_mem m (mem_univ i)⟩

omit [Fintype V] [DecidableEq U] in
@[simp] theorem name_eq {m : U → V} {i j : U} : name m i = name m j ↔ m i = m j :=
  Subtype.ext_iff

omit [Fintype V] [DecidableEq U] in
@[simp] theorem name_val {m : U → V} (i : U) : (name m i).val = m i := rfl

omit [Fintype V] [DecidableEq U] in
theorem name_is {m : U → V} (i : U) (j : Names m) : name m i = j ↔ m i = j.val :=
  Subtype.ext_iff

namespace Surface
variable (a : Surface P C x L) (s : Span C e)
include a s

omit [Fintype V] [DecidableEq U] in
theorem name_center (j : Names (x.m ∘ e)) : C j.val ∧ x.m j.val = j.val := by
  obtain ⟨i,_,v⟩ := mem_image.mp j.property
  rw [← v]; exact ⟨a.internal (s.mem i),a.fixed _ (s.mem i)⟩

omit [Fintype V] [DecidableEq U] in
theorem named (j : Names (x.m ∘ e)) : Face P (region C x.m j.val) j.val x.q L := by
  obtain ⟨i,_,v⟩ := mem_image.mp j.property
  rw [← v]; exact a.faces _ (s.mem i)

omit [Fintype V] [DecidableEq U] in
theorem child (j : Names (x.m ∘ e)) :
    Span (region C x.m j.val) (fun i : Part (name (x.m ∘ e)) j => e i.val) := by
  refine ⟨s.inj.comp Subtype.val_injective,fun i => ⟨s.mem _,congrArg Subtype.val i.property⟩,?_⟩
  rintro k ⟨p,v⟩
  obtain ⟨i,rfl⟩ := s.fill _ p
  exact ⟨⟨i,Subtype.ext v⟩,rfl⟩

omit [Fintype V] [DecidableEq U] in
theorem heads :
    ∃ b : Heads (name (x.m ∘ e)), ∀ j, e (b j).val = j.val := by
  choose u v using fun j => (a.child s j).fill _ (a.named s j).center
  exact ⟨u,v⟩

variable {b : Heads (name (x.m ∘ e))} (p : ∀ j, e (b j).val = j.val)
include p

omit [Fintype V] in
theorem children (j : Names (x.m ∘ e)) :
    (P.pieces e x.q L (name (x.m ∘ e)) j).Good (b j) :=
  (a.named s j).good (a.child s j) _ (p j)

omit a s [Fintype V] [DecidableEq U] in
theorem fullHead (i : U) : e (Port.hub b i) = x.m (e i) := p _

omit p in
theorem weave :
    (Table.join (name (x.m ∘ e)) (P.pieces e x.q L (name (x.m ∘ e)))).act
      (slide (x.B.submatrix e e)) = P.tile e x.q L := by
  apply P.join_tile
  · exact fun i j u => name_eq.mpr (a.mates s i j u)
  · exact fun _ _ n => name_eq.mpr (a.localMap s n)
  · exact a.unit s
  rw [a.contact s]
  ext i j
  simp [exterior]

end Surface
end
end FastLDMI.Arbor
