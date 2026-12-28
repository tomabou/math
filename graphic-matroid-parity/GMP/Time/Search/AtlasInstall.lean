import GMP.Time.Search.AtlasPatch

/-!
# Ten updates or four lookups per history operation
-/

namespace GMP.Search.Atlas.Fast

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open Parcel
variable {n t d : ℕ} {f : Directory} {v : Group} {b : VEB.Index}
variable {s : GMP.Cluster.Store} {p : Tree} {K N H i j e : ℕ}

theorem Writes.steps (g : Writes s N K H v) (m : VEB.Maps b (VEB.layers N) f)
    (n : ℕ) (h : t ≤ 10) :
    ∃ y d, Cost.loop t (fun i z => patch (i,z)) ((s,n,v),b) = (((s,n,v),y),d) ∧
      VEB.Maps y (VEB.layers N) ((claims s n v t).foldl amend f) ∧
      d ≤ 1+t*(209+369*VEB.layers N) := by
  induction t with
  | zero => exact ⟨b,1,rfl,m,by simp⟩
  | succ t ih =>
    obtain ⟨u,d,j,x,r⟩ := ih (Nat.le_of_succ_le h)
    obtain ⟨z,c,w,l,e⟩ := g.patch_spec h x n
    refine ⟨z,d+c+2,?_,?_,?_⟩
    · rw [Cost.loop_succ,j]
      simp only [w]
    · rw [claims_step,List.foldl_append]
      exact l
    rw [Nat.succ_mul]
    omega

theorem Writes.install (g : Writes s N K H v) (m : VEB.Maps b (VEB.layers N) f) (n : ℕ) :
    ∃ y d, Fast.install ((s,n,v),b) = (((s,n,v),y),d) ∧
      VEB.Maps y (VEB.layers N) (filled f s n v) ∧ d ≤ 2091+3690*VEB.layers N := by
  obtain ⟨y,d,e,h,c⟩ := g.steps m n (le_refl 10)
  exact ⟨_,_,e,h,by omega⟩

def names (f : Directory) (a : Four) := mapFour (fun e => (f e).2) a

theorem owner_spec (m : VEB.Maps b (VEB.layers N) f) (x : Valid N e) :
    (owner (b,e)).1 = (b,(f e).2) ∧ (owner (b,e)).2 ≤ 92+151*VEB.layers N := by
  have v : e < VEB.radix (VEB.layers N) := x.2.trans_lt (VEB.enough (x.1.trans x.2))
  obtain ⟨d,q,c⟩ := VEB.get_spec m x.1 v
  simp only [owner,Cost.bind,q,ret]
  exact ⟨trivial,by omega⟩

theorem owners_spec (m : VEB.Maps b (VEB.layers N) f) {a : Four} (u : contained N a) :
    (owners (b,a)).1 = (b,names f a) ∧ (owners (b,a)).2 ≤ 372+604*VEB.layers N := by
  have q : ∀ j, listed a j → Valid N j := by
    intro j v
    obtain ⟨t,r,rfl⟩ := list_item v
    exact u t r
  obtain ⟨w,c⟩ := fourPass_spec (g:=fun e => (f e).2)
    (f:=owner) (fun j v => owner_spec m (q j v))
  exact ⟨w,c.trans (by omega)⟩

theorem names_eq (f : Directory) (a : Four) (j : ℕ) :
    item (names f a) j = (f (item a j)).2 :=
  item_map _ _ _

end GMP.Search.Atlas.Fast

