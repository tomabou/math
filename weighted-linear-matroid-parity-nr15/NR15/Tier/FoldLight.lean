import NR15.Tier.FoldChain
/-! Each axis, and hence each black axis, is charged as a side
axis at most once among all slots of a fixed logarithmic level. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Fold
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b : ℕ}
  {x : Cabinet F} {i j a : Fin n}

variable {q r s : Slot x} {p : Level.Sound n x}

theorem light_end (u : ¬∃ r, Heavy p q r) : Light p q = Body p q := by
  ext i
  exact mem_filter.trans (and_iff_left (fun r w => (u ⟨r,w⟩).elim))

theorem light_child (u : Heavy p q r) : Light p q = Body p q \ Body p r := by
  ext i
  rw [Light,mem_filter,mem_sdiff]
  exact and_congr_right fun _ => ⟨fun h => h r u,fun n s a => heavy_unique u a ▸ n⟩

theorem light_last (u : i ∈ Light p q) (v : i ∈ Body p r) (e : lev p q = lev p r) :
    top r ≤ top q := by
  obtain ⟨w,y⟩ := mem_filter.mp u
  by_contra! t
  obtain ⟨s,d,b⟩ := chain w v t e
  exact y s d (b v)

theorem light_unique (u : i ∈ Light p q) (v : i ∈ Light p r) (e : lev p q = lev p r) :
    q = r := by
  have a := (mem_filter.mp u).1
  have b := (mem_filter.mp v).1
  exact same_slot a b (light_last v a e.symm) ((light_last u b e).trans (depth p q))

theorem lights_disjoint (p : Level.Sound n x) (k : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set (Bucket p k)) (fun q => Light p q.val) := by
  intro q _ r _ n
  exact disjoint_left.mpr fun _ a b => n (Subtype.ext
    (light_unique a b (q.property.trans r.property.symm)))

theorem light_all (p : Level.Sound n x) (k : ℕ) :
    ∑ q : Bucket p k, #(Light p q.val) ≤ n := by
  rw [← card_biUnion (by simpa using lights_disjoint p k)]
  simpa using card_le_univ (univ.biUnion (fun q : Bucket p k => Light p q.val))

theorem light_black (p : Level.Sound n x) (k : ℕ) :
    ∑ q : Bucket p k, #(black x (Light p q.val)) ≤ Level.count x := by
  let h := fun q : Bucket p k => black x (Light p q.val)
  have d : Set.PairwiseDisjoint (↑(univ : Finset (Bucket p k))) h := by
    intro i _ j _ a
    exact (lights_disjoint p k (Set.mem_univ i) (Set.mem_univ j) a).mono
      (filter_subset _ _) (filter_subset _ _)
  let s := univ.biUnion h
  rw [← card_biUnion d]
  have q (i : s) : i.val.val < Level.count x := by
    obtain ⟨a,_,b⟩ := mem_biUnion.mp i.property
    exact (mem_filter.mp b).2
  let f := fun i : s => (⟨i.val.val,q i⟩ : Fin (Level.count x))
  have t : Function.Injective f := fun i j e => Subtype.ext (Fin.ext (show (f i).val = (f j).val from congrArg Fin.val e))
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f t

end NR15.Tier.Fold
