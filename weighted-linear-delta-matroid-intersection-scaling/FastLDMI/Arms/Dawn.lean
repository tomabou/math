import FastLDMI.Arms.Incoming

/-! # Arbitrary choices among the earlier sites, with a fixed tail -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms
open Portal Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {h : V → V}
    {B : Matrix V V K} {s t u q : Finset V} {f g a b x y : V → K}
    {X A : Site V K} {L M P : List (Site V K)}

theorem Cross.twin (c : Cross B s t f g) (l : Broken B s) (r : Broken B t) :
    Twin B (s ∪ t) (echo B s f) (echo B t g) :=
  ⟨(l.flat _).1.1.mono subset_union_left,(r.flat _).1.1.mono subset_union_right,
    c.signal l r⟩

theorem Twin.prepend (v : Twin B t x y) (c : Cross B s t f g) (l : Broken B s)
    (r : Broken B t) : Twin B (s ∪ t) (echo B s f) (wedge g x y) := by
  refine ⟨(l.flat _).1.1.mono subset_union_left,?_,
    c.mix l r (l.signal _) (v.rep _)⟩
  intro i k
  have n : i ∉ t := fun z => k (mem_union_right _ z)
  simp [wedge,v.left _ n,v.right _ n]

def Dawn (h : V → V) (B : Matrix V V K) (s t u : Finset V) (a b : V → K) :=
  ∃ q, q ⊆ s \ t ∧ Whole h q ∧ KernelTest B (q ∪ u) a b

theorem Dawn.refl : Dawn h B s s u a b ↔ KernelTest B u a b := by
  constructor
  · rintro ⟨q,e,_,z⟩
    simp at e
    rwa [e,empty_union] at z
  exact fun z => ⟨∅,empty_subset _,.empty _,by rwa [empty_union]⟩

theorem Dawn.step (n : X.zone ∪ t ⊆ s) (m : Disjoint X.zone t)
    (k : Whole h X.zone) :
    Dawn h B s t u a b ↔ Dawn h B s (X.zone ∪ t) u a b ∨
      ∃ q, Packet h X.zone q ∧ Dawn h B s (X.zone ∪ t) (q ∪ u) a b := by
  have z : (s \ (X.zone ∪ t)) ⊆ s \ t := sdiff_subset_sdiff Subset.rfl subset_union_right
  constructor
  · rintro ⟨q,e,w,v⟩
    by_cases j : (q ∩ X.zone).Nonempty
    · refine Or.inr ⟨_,⟨inter_subset_right,w.meet k,j⟩,q \ X.zone,?_,w.diff k,?_⟩
      · intro i p
        obtain ⟨l,y⟩ := mem_sdiff.mp p
        obtain ⟨o,b⟩ := mem_sdiff.mp (e l)
        exact mem_sdiff.mpr ⟨o,fun n => (mem_union.mp n).elim y b⟩
      rw [← union_assoc,sdiff_union_inter]
      exact v
    left
    refine ⟨q,?_,w,v⟩
    intro i p
    obtain ⟨o,b⟩ := mem_sdiff.mp (e p)
    exact mem_sdiff.mpr ⟨o,fun n => (mem_union.mp n).elim
      (fun y => j ⟨_,mem_inter.mpr ⟨p,y⟩⟩) b⟩
  rintro (⟨_,e,w,v⟩|⟨q,k,p,e,w,v⟩)
  · exact ⟨_,e.trans z,w,v⟩
  have l : X.zone ⊆ s := subset_union_left.trans n
  exact ⟨p ∪ q,union_subset (e.trans z) (fun i y =>
    mem_sdiff.mpr ⟨l (k.sub y),disjoint_left.mp m (k.sub y)⟩),w.join k.whole,
    by rwa [union_assoc]⟩

end FastLDMI.Arms
