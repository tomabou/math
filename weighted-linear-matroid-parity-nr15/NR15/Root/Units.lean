import NR15.Root.Deploy

/-! A subset of the available single-axis names corresponds to an
actual subset of the unconsumed unit columns, with the same size. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Units
open NR53 NR53.Branched Finset
variable {r n : ℕ} {S T U : Selection r} {f : Fin n → Prop} {d : Mem ℕ}
  {m : Fin n → Fin n} {g : ↥S → Fin n} {Z : Finset (Fin n)}

def pending (m : Fin n → Fin n) (g : ↥S → Fin n) (T : Selection r) :=
  axes m g ∅ \ axes m g T

def more (m : Fin n → Fin n) (g : ↥S → Fin n) (T U : Selection r) :=
  axes m g U \ axes m g T

theorem empty (m : Fin n → Fin n) (g : ↥S → Fin n) :
    axes m g S = ∅ := by ext i; simp [member]

theorem sub (m : Fin n → Fin n) (g : ↥S → Fin n) (u : U ⊆ T) :
    axes m g T ⊆ axes m g U := by
  intro k h
  obtain ⟨i,a,rfl⟩ := member.mp h
  exact member.mpr ⟨i,fun v => a (u v),rfl⟩

theorem away (m : Fin n → Fin n) (g : ↥S → Fin n) (T U : Selection r) :
    Disjoint (axes m g T) (more m g T U) :=
  disjoint_left.mpr fun _ h e => (mem_sdiff.mp e).2 h

theorem join (m : Fin n → Fin n) (g : ↥S → Fin n) (u : U ⊆ T) :
    axes m g T ∪ more m g T U = axes m g U :=
  union_sdiff_of_subset (sub m g u)

theorem available (m : Fin n → Fin n) (g : ↥S → Fin n) (T U : Selection r) :
    more m g T U ⊆ pending m g T :=
  sdiff_subset_sdiff (sub m g (empty_subset U)) (Subset.refl _)

variable (h : Pins f m g d)
include h

theorem count (u : T ⊆ S) : (axes m g T).card + T.card = S.card := by
  have v : ((univ : Finset ↥S).filter (fun i => i.val ∉ T)).image Subtype.val = S \ T := by
    ext k; simp [and_comm]
  rw [axes,card_image_of_injective _ h.inject,
    ← card_image_of_injective _ (Subtype.val_injective (p:=(· ∈ S))),v]
  exact card_sdiff_add_card_eq_card u

theorem gain (st : T ⊆ S) (tu : U ⊆ T) :
    (more m g T U).card = (T \ U).card := by
  have x := count h st
  have y := count h (tu.trans st)
  have := card_sdiff_add_card_eq_card tu
  unfold more
  have := card_sdiff_add_card_eq_card (sub m g tu)
  omega

omit h in
theorem choose (z : Z ⊆ pending m g T) :
    ∃ U ⊆ T, more m g T U = Z := by
  let V := ((univ : Finset ↥S).filter (fun i => m (g i) ∈ Z)).image Subtype.val
  have v (i : ↥S) : i.val ∈ V ↔ m (g i) ∈ Z := by simp [V]
  refine ⟨T \ V,sdiff_subset,?_⟩
  ext k
  constructor
  · intro e
    obtain ⟨a,b⟩ := mem_sdiff.mp e
    obtain ⟨i,l,rfl⟩ := member.mp a
    exact (v _).mp (Classical.byContradiction fun nv => l (mem_sdiff.mpr ⟨Classical.byContradiction fun nt =>
      b (member.mpr ⟨i,nt,rfl⟩),nv⟩))
  intro e
  obtain ⟨a,b⟩ := mem_sdiff.mp (z e)
  obtain ⟨i,_,rfl⟩ := member.mp a
  exact mem_sdiff.mpr ⟨member.mpr ⟨i,fun d => (mem_sdiff.mp d).2 ((v _).mpr e),rfl⟩,b⟩

end NR15.Root.Units
