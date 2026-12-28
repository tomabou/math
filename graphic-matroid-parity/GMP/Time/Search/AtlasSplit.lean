import GMP.Time.Search.AtlasTile

/-!
# Preserving the region and depth invariants through a split
-/

namespace GMP.Search.Atlas

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry


variable {s : GMP.Cluster.Store} {p : Tree} {K N H i j e : ℕ}

open Canopy.Tree

variable {v : Canopy.Plan} {M : Multiset ℕ}

theorem old_region (h : j < p.count) :
    regionAt s (p.split i v) j = regionAt s p j := by
  rw [regionAt,shape_old h,regionAt]

theorem new_region (h : j < 5) :
    regionAt s (p.split i v) (p.count+j) = region s (Parcel.part v.1 j) := by
  rw [regionAt,shape_new h]
  rfl

theorem old_children (l : Tiling s K H p) (w : p.node j) (d : 0 < p.base j)
    (a : i ≠ j) {k : ℕ} (h : k < 5) :
    regionAt s (p.split i v) ((p.split i v).base j+k) =
      regionAt s p (p.base j+k) := by
  rw [base_old w.2 a,old_region (l.proper.child w d h).1.2]

theorem Tiling.split (l : Tiling s K H p) (u : p.leaf i)
    (b : Parcel.Balanced s K H (p.shape i) M v.1) : Tiling s K H (p.split i v) := by
  constructor
  · exact l.proper.split u _
  · rw [shape_old l.proper.one,l.root]
  · intro j w
    rcases cases_node w with a|⟨k,h,rfl⟩
    · rw [shape_old a.2]
      exact l.valid _ a
    rw [shape_new h]
    exact b.valid _ h
  · intro j w
    rcases cases_node w with a|⟨k,h,rfl⟩
    · rw [shape_old a.2,depth_old a.2]
      exact l.rank _ a
    rw [shape_new h,depth_new h]
    exact Nat.succ_le_succ ((l.rank _ u.1).trans (b.progress _ h))
  · intro j w d k h e q
    rcases cases_node w with a|⟨t,f,rfl⟩
    · rw [old_region a.2]
      by_cases y : i = j
      · subst j
        rw [base_split u.1.2,new_region h] at q
        exact b.inside _ h _ q
      rw [base_old a.2 y] at d
      rw [old_children l a d y h] at q
      exact l.nested _ a d _ h _ q
    rw [base_new f] at d
    omega
  intro j w d e q
  rcases cases_node w with a|⟨t,f,rfl⟩
  · rw [old_region a.2] at q
    by_cases y : i = j
    · subst j
      rw [base_split u.1.2]
      obtain ⟨k,⟨h,r⟩,uniq⟩ := b.cover _ q
      refine ⟨k,⟨h,by rw [new_region h]; exact r⟩,?_⟩
      intro x z
      exact uniq _ ⟨z.1,by rw [← new_region (i:=i) (p:=p) z.1]; exact z.2⟩
    rw [base_old a.2 y] at d
    obtain ⟨k,⟨h,r⟩,uniq⟩ := l.partition _ a d _ q
    refine ⟨k,⟨h,by rw [old_children l a d y h]; exact r⟩,?_⟩
    intro x z
    exact uniq _ ⟨z.1,by rw [← old_children (v:=v) l a d y z.1]; exact z.2⟩
  rw [base_new f] at d
  omega

end GMP.Search.Atlas

