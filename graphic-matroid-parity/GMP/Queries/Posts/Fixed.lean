import GMP.Queries.Posts.Service

/-!
# A read-only comparison of two columns

This lemma uses the actual scalar reply of the first inquiry as
the excluded color of the second.
-/

namespace GMP.Queries.Posts

open GMP.Cost GMP.Panels GMP.Panels.Dispatch Classes

variable {S : Type} (D : Service S) (s : S) (k : Dispatch.Keys)

theorem ordinary_fixed (h : ∀ i ≤ 2, ∀ ban,
    (D.directory.seek.run (s,k,i,ban)).1.1 = s) : (ordinary D (s,k)).1.2.1 = s := by
  have a := h 0 (by decide)
  have b := h 1 (by decide)
  have c := h 2 (by decide)
  simp only [ordinary,frame,comparator_eq,a,b,c]

theorem limited_fixed {J : Type} (L : Lookup J)
    (h : let u := D.directory.seek.run (s,k,3,free)
         u.1.1 = s ∧ L.Partial 1 free u.1.2)
    (g : ∀ i, L.front.keep i = true → L.d i ≠ 0 →
      (D.directory.seek.run (s,k,4,exclude (L.report i))).1.1 = s) :
    (restricted D (s,k)).1.2.1 = s := by
  obtain ⟨same,t,law,found,_,color⟩ := h
  unfold restricted frame
  dsimp only
  rw [privateCompare_eq]
  rcases law.free_cases with ⟨miss,_⟩|⟨i,keep,nz,rfl⟩
  · rw [found,miss,ite_eq_right_of_eq_false _ _ (by decide)]
    exact same
  · have ban : exclude (D.directory.seek.run (s,k,3,free)).1.2 = exclude (L.report i) :=
      congrArg (Prod.mk true) color
    rw [found,ite_eq_left (show (L.report i).1 = true by rfl),same,ban]
    exact g _ keep nz

end GMP.Queries.Posts
