import Rank2.Online.Base

/-! Primitive list generation used by the composite listings. -/
set_option autoImplicit false
namespace Rank2.Online
open Address
variable {I J : Type}

def onto (f : I → J) (r : List J) : List I → Run (List J)
  | [] => .step r 8
  | i::l =>
    let t := onto f r l
    ⟨f i :: t.val,16+t.work,t.peak⟩

theorem onto_ok (f : I → J) (r : List J) (l : List I) :
    (onto f r l).val = l.map f ++ r ∧
      (onto f r l).work = 16*l.length+8 ∧ (onto f r l).peak=0 := by
  induction l with
  | nil => simp [onto,Run.step]
  | cons i l ih =>
    simp only [onto,List.length_cons,List.map_cons,List.cons_append,ih.1,ih.2.1,ih.2.2]
    exact ⟨trivial,by omega,trivial⟩

def rows (r : List J) : List I → Run (List (I × J))
  | [] => .step [] 8
  | i::l =>
    let u := rows r l
    let v := onto (Prod.mk i) u.val r
    ⟨v.val,16+u.work+v.work,0⟩

theorem rows_ok (r : List J) (l : List I) :
    (rows r l).val = l ×ˢ r ∧
      (rows r l).work = 16*(l.length*r.length)+24*l.length+8 ∧ (rows r l).peak=0 := by
  induction l with
  | nil => simp [rows,Run.step]
  | cons i l ih =>
    rw [rows,List.product_cons]
    simp only [(onto_ok _ _ _).1,(onto_ok _ _ _).2.1,ih.1,ih.2.1,
      List.length_cons,Nat.succ_mul]
    exact ⟨trivial,by omega,trivial⟩

theorem Sorted.prod [Address I] [Address J] {l : List I} {r : List J}
    (hl : Sorted l) (hr : Sorted r) : Sorted (l ×ˢ r) := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun i _ => List.pairwise_map.mpr (List.Pairwise.imp ?_ hr),?_⟩
  · exact fun h => Nat.add_lt_add_left h _
  · refine List.Pairwise.imp ?_ hl
    intro i i' h x hx y hy
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j',_,rfl⟩ := List.mem_map.mp hy
    exact mul_mono h j j'

theorem Sorted.sum [Address I] [Address J] {l : List I} {r : List J}
    (hl : Sorted l) (hr : Sorted r) :
    Sorted (I:=I ⊕ J) (l.map Sum.inl ++ r.map Sum.inr) := by
  apply List.pairwise_append.mpr
  refine ⟨List.pairwise_map.mpr hl,
    List.pairwise_map.mpr (List.Pairwise.imp (fun h => Nat.add_lt_add_left h _) hr),?_⟩
  intro x hx y hy
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
  exact (Address.lt i).trans_le (Nat.le_add_right ..)

theorem Sorted.option [Address I] {l : List I} (hl : Sorted l) :
    Sorted (none::l.map some) := by
  refine List.pairwise_cons.mpr ⟨?_,
    List.pairwise_map.mpr (List.Pairwise.imp (fun h => Nat.succ_lt_succ h) hl)⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact Nat.zero_lt_succ _

namespace Listing
variable {a b m n : ℕ}

theorem listCost_mono (a : ℕ) (h : m ≤ n) : listCost a m ≤ listCost a n :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (limit_mono h))
    (Nat.succ_le_succ h))

theorem listCost_plus (a b n : ℕ) :
    listCost (a+b) n = listCost a n + listCost b n := Nat.add_mul ..

theorem listCost_extra (n : ℕ) : 128*n+128 ≤ listCost 1 n := by
  have h : 128 ≤ 512 * limit n := by unfold limit;omega
  rw [listCost,Nat.one_mul,← Nat.mul_succ]
  exact Nat.mul_le_mul_right _ h

end Listing
end Rank2.Online
