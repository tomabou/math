import GMP.Time.Search.AtlasOwner

/-!
# The current-region dictionary after overwriting left endpoints
-/

namespace GMP.Search.Atlas

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

variable {s : GMP.Cluster.Store} {p : Tree} {K N H i j e : ℕ}

open Parcel Canopy.Tree

variable {f : Directory} {v : Canopy.Plan} {M : Multiset ℕ}

theorem new_leaf (a : i < p.count) (h : j < 5) :
    (p.split i v).leaf (p.count+j) :=
  ⟨new_range h a,base_new h⟩

theorem old_leaf (u : p.leaf j) (n : i ≠ j) : (p.split i v).leaf j :=
  ⟨old_range u.1,(base_old u.1.2 n).trans u.2⟩

theorem leaf_cases (a : p.node i) (h : (p.split i v).leaf j) :
    (p.leaf j ∧ i ≠ j) ∨ ∃ t < 5, j = p.count+t := by
  rcases cases_node h.1 with old|w
  · have eq := h.2
    by_cases n : i = j
    · subst j
      rw [base_split a.2] at eq
      exact ((a.1.trans a.2).ne' eq).elim
    exact .inl ⟨⟨old,(base_old (v:=v) old.2 n).symm.trans eq⟩,n⟩
  exact .inr w

theorem Indexed.split (g : GMP.Near.Physical s N K H) (l : Tiling s K H p)
    (t : Indexed s N p f) (u : p.leaf i) (b : Balanced s K H (p.shape i) M v.1) :
    Indexed s N (p.split i v) (filled f s p.count v.1) := by
  have owners : ∀ j, (p.split i v).leaf j →
      Owner s (filled f s p.count v.1) j ((p.split i v).shape j) := by
    intro j h
    rcases leaf_cases u.1 h with ⟨q,d⟩|⟨z,a,rfl⟩
    · rw [shape_old q.1.2]
      exact t.previous g l u b q d
    rw [shape_new a]
    exact t.installed g l u b a
  refine ⟨?_,owners⟩
  intro x h
  have some : ∃ j, (p.split i v).leaf j ∧ regionAt s (p.split i v) j x := by
    obtain ⟨r,y⟩ := t.locate _ h
    by_cases d : i = (f x).2
    · rw [← d] at y
      obtain ⟨a,⟨d',q⟩,_⟩ := b.cover _ y
      exact ⟨_,new_leaf u.1.2 d',by rw [new_region d']; exact q⟩
    exact ⟨_,old_leaf r d,by rw [old_region r.1.2]; exact y⟩
  obtain ⟨j,a,d⟩ := some
  rw [owners _ a _ d]
  exact ⟨a,d⟩

theorem Indexed.unique (g : Indexed s N p f) (u : p.leaf i) (h : regionAt s p i e) :
    (f e).2 = i := congrArg Prod.snd (g.owns i u e h)

end GMP.Search.Atlas

