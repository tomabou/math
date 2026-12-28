import GMP.Reduction.Array

/-!
# Stable ranking of a scalar array

The input indices break ties. The proof-only list witnesses turn the
counting passes into order and permutation properties of indexed reads.
-/

namespace GMP.Near.Radix

open GMP.Cost GMP.Reduction.ArrayCode

abbrev Relation := ℕ → ℕ → Prop

def Ordered (n : ℕ) (r : Relation) (a : Array ℕ) :=
  ∃ l : List (Fin n), l.Perm (List.finRange n) ∧
    a.toList = l.map Fin.val ∧ l.Pairwise (fun i j => r i.val j.val)

def priority (key : ℕ → ℕ) (r : Relation) (i j : ℕ) :=
  key i < key j ∨ key i = key j ∧ r i j

structure Permutation (n : ℕ) (a : Array ℕ) : Prop where
  size : a.size = n
  valid : ∀ i < n, load a i < n
  injective : ∀ i < n, ∀ j < n, load a i = load a j → i = j
  onto : ∀ i < n, ∃ j < n, load a j = i

variable {n i j m c : ℕ} {r : Relation} {a : Array ℕ} {g : ℕ → ℕ} {d : Digit}

theorem Ordered.perm (h : Ordered n r a) : Permutation n a := by
  obtain ⟨l,perm,eq,_⟩ := h
  have len := perm.length_eq.trans List.length_finRange
  have nodup := perm.nodup_iff.mpr (List.nodup_finRange n)
  constructor
  · rw [← Array.length_toList,eq,List.length_map,len]
  · intro i hi
    rw [load_map eq (hi.trans_eq len.symm)]
    exact Fin.isLt _
  · intro i hi j hj same
    rw [load_map eq (hi.trans_eq len.symm),load_map eq (hj.trans_eq len.symm)] at same
    exact nodup.getElem_inj_iff.mp (Fin.ext same)
  intro i hi
  let x : Fin n := ⟨i,hi⟩
  obtain ⟨j,good⟩ := List.get_of_mem (perm.mem_iff.mpr (List.mem_finRange x))
  refine ⟨j.val,j.isLt.trans_eq len,?_⟩
  rw [load_map eq j.isLt]
  exact congrArg Fin.val good

theorem Ordered.lt (h : Ordered n r a) (hi : i < j) (hj : j < n) : r (load a i) (load a j) := by
  obtain ⟨l,p,eq,rel⟩ := h
  have len := p.length_eq.trans List.length_finRange
  rw [load_map eq ((hi.trans hj).trans_eq len.symm),load_map eq (hj.trans_eq len.symm)]
  exact List.pairwise_iff_getElem.mp rel _ _ _ _ hi

theorem start (n : ℕ) :
    Ordered n (· < ·) (tabulate n ret).1 ∧ (tabulate n ret).2 ≤ 3+n*7 := by
  have eq (i) (hi : i < n) : (List.range n)[i]? = some (ret i).1 := by simp [ret,hi]
  obtain ⟨init,cost⟩ := tabulate_list ret (List.length_range (n := n)) eq (c := 0)
    (fun _ _ => le_rfl)
  exact ⟨⟨_,.refl _,init.trans (range_map n).symm,List.pairwise_lt_finRange n⟩,cost⟩

theorem Ordered.pass (h : Ordered n r a) (fits : ∀ i < n, g i < m)
    (spec : ∀ i < n, (d i).1 = g i ∧ (d i).2 ≤ c) :
    Ordered n (priority g r) (GMP.Reduction.ArrayCode.pass d a m).1 ∧
      (GMP.Reduction.ArrayCode.pass d a m).2 ≤ 15+11*m+n*(2*c+26) := by
  obtain ⟨l,p,eq,rel⟩ := h
  let digit : Fin n → Fin m := fun x => ⟨g x,fits _ x.isLt⟩
  have reads : Realizes d digit c := fun x => spec _ x.isLt
  obtain ⟨sorted,cost⟩ := reads.sort eq
  rw [p.length_eq,List.length_finRange] at cost
  refine ⟨⟨_,(Reduction.Radix.pass_perm digit _).trans p,sorted,?_⟩,cost⟩
  apply (Reduction.Radix.pass_order digit rel).imp
  intro x y less
  exact less.imp id (fun both => ⟨congrArg Fin.val both.1,both.2⟩)

end GMP.Near.Radix
