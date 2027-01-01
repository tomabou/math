import FastLDMI.HI.Delete

/-!
# Projecting a laminar family onto the surviving positions

The real pair set distinguishes all cuts. It reflects inclusion as
well, since disjoint cuts have disjoint nonempty real sets and strict
containment strictly increases the real set.
-/
namespace FastLDMI.HI
open LDMI Finset Frozen

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] {F : Frozen T I R K} {w : Finset R} {j : R}
    {e u : Finset (V T I R) × ℕ} {C D : Finset (V T I R)}

def trim (w : Finset R) (C : Finset (V T I R)) := C ∩ slots univ univ w
def trimEdge (w : Finset R) (e : Finset (V T I R) × ℕ) := (trim w e.1,e.2)

@[simp] theorem mem_trim {x : V T I R} :
    x ∈ trim w C ↔ x ∈ C ∧ x ∈ slots univ univ w := mem_inter

theorem trim_mono (h : C ⊆ D) : trim w C ⊆ trim w D := inter_subset_inter h Subset.rfl

@[simp] theorem real_trim (w : Finset R) (C : Finset (V T I R)) :
    realSet (trim w C) = realSet C := by
  ext i
  simp

theorem splits_trim : splits (trim w C) j ↔ splits C j ∧ j ∈ w := by
  simp [splits]
  grind

theorem trim_proper (p : ProperCut F.used e.1) (m : e ∈ F.cuts) :
    ProperCut F.keep (trim F.keep e.1) := by
  obtain ⟨j,s,b,mj,_,n,eq⟩ := p
  have k : j ∈ F.keep :=
    Frozen.keep_iff.mpr ⟨mj,e,m,by rw [eq]; simp [splits,n]⟩
  refine ⟨j,s,b ∩ F.keep,k,inter_subset_right,fun u => n (mem_inter.mp u).1,?_⟩
  rw [eq,trim,insert_inter_of_mem (mem_tip.mpr k)]
  congr 1
  ext i
  rcases i with _|((_|_)|(_|_)) <;> simp [slots]

variable [Fintype R] [Field K] {M : Mat (Axes T I) K} {d : ℕ} {time : R → ℕ}

namespace Prepared
variable (p : Prepared F M d time)
include p

theorem via_real (he : e ∈ F.cuts) (hu : u ∈ F.cuts)
    (s : realSet e.1 ⊆ realSet u.1) : e.1 ⊆ u.1 := by
  rcases p.laminar _ he _ hu with sub|back|sep
  · exact sub
  · exact by_contra fun n => (p.growth _ hu _ he ⟨back,n⟩).2 s
  obtain ⟨i,m⟩ := p.inhabited _ he
  exact False.elim (disjoint_left.mp sep (in_realSet.mp m) (in_realSet.mp (s m)))

theorem trim_subset (he : e ∈ F.cuts) (hu : u ∈ F.cuts) :
    trim w e.1 ⊆ trim w u.1 ↔ e.1 ⊆ u.1 := by
  refine ⟨fun s => p.via_real he hu ?_,trim_mono⟩
  simpa using real_mono s

theorem trim_distinct (w : Finset R) :
    ((F.cuts.map (trimEdge w)).map Prod.fst).Nodup := by
  have eq : (F.cuts.map (trimEdge w)).map Prod.fst =
      (F.cuts.map Prod.fst).map (trim w) := by simp [trimEdge,Function.comp_def]
  rw [eq]
  apply List.Nodup.map_on _ p.distinct
  intro x hx y hy same
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hy
  exact Subset.antisymm ((p.trim_subset he hu).mp same.le) ((p.trim_subset hu he).mp same.ge)

omit p [Fintype R] [Field K] in
theorem retained (h : j ∈ F.keep) :
    ∃ e ∈ F.cuts.map (trimEdge F.keep), splits e.1 j := by
  obtain ⟨_,e,m,s⟩ := Frozen.keep_iff.mp h
  exact ⟨_,List.mem_map.mpr ⟨e,m,rfl⟩,splits_trim.mpr ⟨s,h⟩⟩

end Prepared
end FastLDMI.HI
