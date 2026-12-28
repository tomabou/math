import GMP.Time.Search.CanopyRise
import GMP.Time.Search.WeightedSplit

/-!
# A history of weighted one-hole partitions
-/

namespace GMP.Search.Atlas

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

abbrev Tree := Canopy.Tree

variable {s : GMP.Cluster.Store} {p : Tree} {K N H i j e : ℕ}

def regionAt (s : Store) (p : Tree) (i : ℕ) : ℕ → Prop := region s (p.shape i)

structure Tiling (s : Store) (K H : ℕ) (p : Tree) : Prop where
  proper : p.Proper
  root : p.shape 1 = (K,0)
  valid : ∀ i, p.node i → Parcel.Good s K (p.shape i)
  rank : ∀ i, p.node i → p.depth i ≤ Parcel.height s H (p.shape i) + 1
  nested : ∀ i, p.node i → 0 < p.base i → ∀ j < 5, ∀ e,
    regionAt s p (p.base i+j) e → regionAt s p i e
  partition : ∀ i, p.node i → 0 < p.base i → ∀ e, regionAt s p i e →
    ∃! j, j < 5 ∧ regionAt s p (p.base i+j) e

variable {d b : ℕ} {v : Canopy.Plan} {M : Multiset ℕ}

theorem initial (s : Store) (a : 0 < K) (H d b : ℕ) :
    Tiling s K H (Canopy.root K d b) := by
  let r := Canopy.root K d b
  have one : ∀ i, r.node i → i = 1 := by
    intro i u
    change 0 < i ∧ i < 2 at u
    omega
  refine ⟨Canopy.Tree.proper_root ..,rfl,?_,?_,?_,?_⟩
  · intro i u
    rw [one i u]
    exact Parcel.Good.whole ⟨a,le_rfl⟩ _
  · intro i u
    rw [one i u]
    exact Nat.succ_le_succ (Nat.zero_le _)
  · intro i u
    rw [one i u]
    exact fun h => (Nat.lt_irrefl 0 h).elim
  intro i u
  rw [one i u]
  exact fun h => (Nat.lt_irrefl 0 h).elim

namespace Tiling

variable (l : Tiling s K H p)
include l

theorem cap (g : GMP.Near.Physical s N K H) (a : p.node i) :
    p.depth i ≤ Parcel.roof H :=
  (l.rank i a).trans (Parcel.height_bound g (l.valid i a))

theorem whole (g : GMP.Near.Physical s N K H) (h : Valid N e) : regionAt s p 1 e := by
  rw [regionAt,l.root,Parcel.full g]
  exact g.root h

theorem above (a : p.node i) (h : p.node j) (q : p.parent j = i)
    (u : regionAt s p j e) : regionAt s p i e := by
  obtain ⟨z,x,y⟩ := (l.proper.family i j a h).mp q
  have v := l.nested i a z (j-p.base i) (by omega) e
  rw [Nat.add_sub_of_le x] at v
  exact v u

end Tiling

end GMP.Search.Atlas

