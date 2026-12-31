import Rank2.Large.Order
import Rank2.Large.Issue

/-! Fixed batches of input labels. Coverage grows monotonically
even when an entire old group is later dropped. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Finset Site
variable {m a k h : ℕ} {B I J : Type} [Fintype B] [Online.Address B] [DecidableEq B]

structure Batches (m : ℕ) (B : Type) (h : ℕ) where
  block : B → Finset (Fin m)
  owner : Fin m → B
  contains : ∀ i, i ∈ block (owner i)
  size : ∀ j, (block j).card ≤ h

namespace Batches

def consecutive (hh : 0 < h) (hm : m ≤ k*h) : Batches m (Fin k) h where
  block j := univ.filter fun i => i.val/h = j.val
  owner i := ⟨i.val/h,(Nat.div_lt_iff_lt_mul hh).mpr (i.isLt.trans_le hm)⟩
  contains i := mem_filter.mpr ⟨mem_univ _,rfl⟩
  size j := by
    let f : Fin m → Fin h := fun i => ⟨i.val % h,Nat.mod_lt _ hh⟩
    let D := (univ : Finset (Fin m)).filter fun i => i.val/h = j.val
    have he : Set.InjOn f (D : Set (Fin m)) := by
      intro x hx y hy he
      have h₁ : x.val/h = j.val := (mem_filter.mp hx).2
      have h₂ : y.val/h = j.val := (mem_filter.mp hy).2
      have h₃ : x.val%h = y.val%h := congrArg Fin.val he
      apply Fin.ext
      exact (Nat.mod_add_div x.val h).symm.trans (by rw [h₃,h₁,← h₂,Nat.mod_add_div])
    exact (card_image_of_injOn he).ge.trans ((card_le_univ _).trans (Fintype.card_fin _).le)

variable (c : Batches m B h)

def union (l : List B) := l.toFinset.biUnion c.block

omit [Fintype B] [Online.Address B] in
theorem union_cons (j : B) (l : List B) :
    c.union (j::l) = c.block j ∪ c.union l := by
  ext i; simp [union,mem_biUnion]

@[simp] theorem union_all : c.union (Online.ordered univ) = univ := by
  apply eq_univ_iff_forall.mpr
  intro i
  exact mem_biUnion.mpr ⟨c.owner i,by simp,c.contains i⟩

def cells (p : Zones (Fin m)) (j : B) := covered p (c.block j)

def right (p : Zones (Fin m)) (α : Site m I J) (j : B) := c.cells p j ∪ α.W

def registry (p : Zones (Fin m)) (α : Site m I J) (j : B) :=
  Large.active (c.cells p j) α.W α.Y

omit [Fintype B] [DecidableEq B] [Online.Address B] in
theorem monotone {p q : Zones (Fin m)} (hp : p.Later q) (j : B) : c.cells p j ⊆ c.cells q j :=
  coords_le (hp.cover _)

omit [Fintype B] [DecidableEq B] [Online.Address B] in
theorem card {p : Zones (Fin m)} (hp : p.Valid a) (j : B) :
    (c.cells p j).card ≤ h*a*2 := by
  rw [cells,covered,coords_size]
  exact Nat.mul_le_mul_right _ ((Zones.cover_le hp _).trans (Nat.mul_le_mul_right _ (c.size j)))

omit [Fintype B] [DecidableEq B] [Online.Address B] in
theorem right_monotone {p q : Zones (Fin m)} {α β : Site m I J}
    (hp : p.Later q) (hw : α.W ⊆ β.W) (j : B) :
    c.right p α j ⊆ c.right q β j :=
  union_subset_union (c.monotone hp j) hw

omit [Fintype B] [DecidableEq B] [Online.Address B] in
theorem registry_monotone {p q : Zones (Fin m)} {α β : Site m I J}
    (hp : p.Later q) (hw : α.W ⊆ β.W) (hy : α.Y ⊆ β.Y) (j : B) :
    c.registry p α j ⊆ c.registry q β j := by
  have hb := c.monotone hp j
  rintro (i|i|i) hi
  · simpa [registry,active] using union_subset_union hb hw (x := i)
      (by simpa [registry,active] using hi)
  · simpa [registry,active] using hy (x := i) (by simpa [registry,active] using hi)
  · simpa [registry,active] using hb (x := i) (by simpa [registry,active] using hi)

end Batches
end Rank2.Large
