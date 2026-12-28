import GMP.Time.Search.Bin

/-!
# Correctness and doubling under a physical shift

A change of representative doubles the class size of every moved
vertex. Vertices on the large side do not lose volume.
-/

namespace GMP.Search.Union

variable {d : Data} {N i j k x y z : ℕ}

theorem shift_valid (v : Valid d N) (hi : i < N) (hj : j < N)
    (ne : i ≠ j) (hk : k < N) (inClass : d.rep k = i ∨ d.rep k = j) :
    Valid (shift d i j k) N := by
  obtain ⟨sz1,sz2,sz3⟩ := shift_lengths v i j k
  refine ⟨sz1,sz2,sz3,?_,?_,?_,?_⟩
  · intro x hx
    rw [shift_rep v hi _ _ hx]
    split
    · exact hj
    exact v.bound _ hx
  · intro x hx
    rw [shift_root v hi hj _ hx,shift_rep v hi _ _ hx]
    split
    · next e =>
      refine ⟨hk,?_⟩
      rw [shift_rep v hi _ _ hk]
      split_ifs <;> omega
    · next e =>
      obtain ⟨bd,canonical⟩ := v.canon x hx
      rw [shift_rep v hi _ _ bd,canonical]
      exact ⟨bd,rfl⟩
  · intro z hz x
    rw [shift_bag v _ _ _ hz]
    by_cases h : x < N
    · rw [shift_rep v hi _ _ h]
      split_ifs <;>
        simp only [Array.toList_append,List.mem_append,List.not_mem_nil,
          v.exactBag _ hi,v.exactBag _ hj,v.exactBag z hz,h,true_and] <;> grind only
    simp only [h,false_and]
    split_ifs <;>
        simp only [Array.toList_append,List.mem_append,List.not_mem_nil,
          v.exactBag _ hi,v.exactBag _ hj,v.exactBag z hz,h,false_and,or_self]
  · intro z hz
    rw [shift_bag v _ _ _ hz]
    split
    · rw [Array.toList_append]
      exact List.nodup_append.mpr ⟨v.unique _ hj,v.unique _ hi,fun _ hu _ hw eq => v.disjoint hj hi ne.symm (eq ▸ hu) hw⟩
    split
    · simp
    exact v.unique z hz

theorem shift_count (v : Valid d N) (i k : ℕ) (hj : j < N) :
    (shift d i j k).count j = d.count j + d.count i := by
  rw [Data.count,shift_bag v _ _ _ hj,ite_eq_left rfl,Array.size_append]
  rfl

theorem shift_mono (v : Valid d N) (hi : i < N) (hj : j < N)
    (k : ℕ) (hx : x < N) : d.volume x ≤ (shift d i j k).volume x := by
  have bd := v.bound _ hx
  rw [Data.volume,Data.volume,shift_rep v hi _ _ hx]
  by_cases h : d.rep x = i
  · rw [ite_eq_left h,shift_count v i k hj,h]
    omega
  rw [ite_eq_right h]
  by_cases h' : d.rep x = j
  · rw [h',shift_count v i k hj]
    omega
  rw [Data.count,Data.count,shift_bag v _ _ _ bd,ite_eq_right h',ite_eq_right h]

theorem shift_doubles (v : Valid d N) (hi : i < N) (hj : j < N)
    (k : ℕ) (le : d.count i ≤ d.count j) (mem : x ∈ (d.bag i).toList) :
    2 * d.volume x ≤ (shift d i j k).volume x := by
  obtain ⟨hx,eq⟩ := (v.exactBag i hi x).mp mem
  rw [Data.volume,Data.volume,shift_rep v hi _ _ hx,ite_eq_left eq,shift_count v i k hj,eq]
  omega

end GMP.Search.Union
