import GMP.Tour.Sort

/-!
# Order permutations for the two directions of a translation
-/

namespace GMP.Tour.Order

open GMP.Cost GMP.Reduction.ArrayCode GMP.Shell

def indices (key : Digit) (n bits : ℕ) :=
  Cost.bind (tabulate n ret) (sort key bits)

theorem checkedIndices {F E : Type} [Field F] [DecidableEq F]
    {key : E → Digit} {n bits : E → ℕ}
    (hk : ReadDigit F key) (hn : View F n) (hb : View F bits) :
    Checked F (fun z => keep z (indices (key z) (n z) (bits z))) :=
  .pipe (checkedIds hn) (checkedSort hk hb)

structure Indexing (key : Digit) (n : ℕ) (a : Array ℕ) : Prop where
  perm : a.toList.Perm (List.range n)
  sorted : a.toList.Pairwise (fun i j => (key i).1 ≤ (key j).1)

variable {key : Digit} {n bits c i j : ℕ} {a : Array ℕ}

theorem indices_spec (price : ∀ i < n, (key i).2 ≤ c)
    (fit : ∀ i < n, (key i).1 < 2^bits) :
    Indexing key n (indices key n bits).1 ∧
    (indices key n bits).2 ≤ 6+7*n+bits*(42+n*(2*c+34)) := by
  obtain ⟨ids,c₀⟩ := ids_spec n
  have sz : (tabulate n ret).1.size = n := by rw [← Array.length_toList,ids,List.length_range]
  obtain ⟨perm,sorted,cost⟩ := sort_spec (xs := (tabulate n ret).1) (key := key)
    (bits := bits) (c := c)
    (fun i hi => price i (by rwa [ids,List.mem_range] at hi))
    (fun i hi => fit i (by rwa [ids,List.mem_range] at hi))
  rw [ids] at perm
  rw [sz] at cost
  exact ⟨⟨perm,sorted⟩,by simp only [indices,Cost.bind]; omega⟩

namespace Indexing

theorem size (h : Indexing key n a) : a.size = n := by
  simpa using h.perm.length_eq

theorem bound (h : Indexing key n a) (hi : i < n) : load a i < n := by
  have mem := List.mem_of_getElem? (get_load a i (by rw [h.size]; exact hi))
  exact List.mem_range.mp (h.perm.mem_iff.mp mem)

theorem onto (h : Indexing key n a) (hi : i < n) :
    ∃ j < n, load a j = i := by
  have mem := h.perm.mem_iff.mpr (List.mem_range.mpr hi)
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp mem
  rw [Array.length_toList,h.size] at hj
  exact ⟨j,hj,by rw [load_eq (by rw [h.size]; exact hj)]; simpa using eq⟩

theorem inj (h : Indexing key n a) (hi : i < n) (hj : j < n)
    (eq : load a i = load a j) : i = j := by
  have nd := h.perm.nodup_iff.mpr List.nodup_range
  have hi' : i < a.size := by rw [h.size]; exact hi
  have hj' : j < a.size := by rw [h.size]; exact hj
  rw [load_eq hi',load_eq hj'] at eq
  have same : (⟨i,by simpa⟩ : Fin a.toList.length) = ⟨j,by simpa⟩ := by
    rw [← nd.get_inj_iff]
    simpa only [List.get_eq_getElem,Array.getElem_toList] using eq
  exact congrArg Fin.val same

theorem le (h : Indexing key n a) (le : i ≤ j) (hj : j < n) :
    (key (load a i)).1 ≤ (key (load a j)).1 := by
  rcases le.eq_or_lt with rfl|lt
  · exact le_rfl
  have hi' : i < a.size := by rw [h.size]; omega
  have hj' : j < a.size := by rw [h.size]; exact hj
  rw [load_eq hi',load_eq hj']
  have eq (k) (hk : k < a.size) : a[k] = a.toList[k]'(by simpa) :=
    (Array.getElem_toList (by simpa)).symm
  rw [eq i hi',eq j hj']
  exact List.pairwise_iff_getElem.mp h.sorted i j (by simpa) (by simpa) lt

end Indexing
end GMP.Tour.Order
