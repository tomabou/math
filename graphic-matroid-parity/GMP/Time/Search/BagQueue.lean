import GMP.Time.Search.MinQueue

/-!
# A multiset invariant retaining duplicate priority keys
-/

namespace GMP.Search.Tournament

def entry (x : ℕ) : Multiset ℕ := if x = 0 then 0 else {x-1}

def bag (n : ℕ) (f : Names) := ∑ i ∈ Finset.range n, entry (f i)

def Supports (n : ℕ) (f : Names) := ∀ i, n ≤ i → f i = 0

def Holds (n t : ℕ) (q : Queue) (s : Multiset ℕ) :=
  ∃ f, Valid n f q ∧ Supports t f ∧ bag n f = s

variable {n t i j x : ℕ} {f : Names} {q : Queue} {s : Multiset ℕ}

theorem entry_zero : entry 0 = 0 := rfl
theorem entry_succ (x : ℕ) : entry (x+1) = {x} := by simp [entry]

theorem bag_iff :
    x ∈ bag n f ↔ ∃ i < n, f i = x+1 := by
  simp only [bag,Multiset.mem_sum,Finset.mem_range]
  apply exists_congr
  intro k
  apply and_congr_right
  intro _
  unfold entry
  cases f k <;> simp; omega

theorem change_balance (hi : i < n) (v : ℕ) :
    bag n (changeAt f i v) + entry (f i) = bag n f + entry v := by
  have mem := Finset.mem_range.mpr hi
  have eq : ∑ k ∈ (Finset.range n).erase i, entry (changeAt f i v k) =
      ∑ k ∈ (Finset.range n).erase i, entry (f k) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [changeAt,ite_eq_right (Finset.mem_erase.mp hk).1]
  unfold bag
  rw [← Finset.sum_erase_add _ _ mem,eq,← Finset.sum_erase_add _ (fun k => entry (f k)) mem,
    changeAt,ite_eq_left rfl]
  ac_rfl

theorem Supports.add (h : Supports t f) (v : ℕ) : Supports (t+1) (changeAt f t v) := by
  intro i hi
  rw [changeAt,ite_eq_right (by omega : i ≠ t),h i (by omega)]

theorem Supports.clear (h : Supports n f) (i : ℕ) : Supports n (changeAt f i 0) := by
  intro k hk
  simp [changeAt,h k hk]

theorem empty_holds (n : ℕ) : Holds n 0 (fresh n).1 0 :=
  ⟨_,(fresh_spec n).1,fun _ _ => rfl,by simp [bag,entry_zero]⟩

theorem Holds.snoc (h : Holds n t q s) (ht : t < n) (v : ℕ) :
    Holds n (t+1) (update (q,t,v+1)).1 (s+{v}) ∧
      (update (q,t,v+1)).2 ≤ 9+20*Time.width n := by
  obtain ⟨f,valid,support,rfl⟩ := h
  obtain ⟨ok,bill⟩ := valid.insert ht (v+1)
  have eq := change_balance (f := f) ht (v+1)
  rw [support _ le_rfl,entry_zero,add_zero,entry_succ] at eq
  exact ⟨⟨_,ok,support.add _,eq⟩,bill⟩

theorem Holds.remove (h : Holds n n q s) (occupied : s ≠ 0) :
    let z := pop q
    ∃ t, Holds n n z.1.1 t ∧ s = (z.1.2.1-1) ::ₘ t ∧
      (∀ x ∈ t, z.1.2.1-1 ≤ x) ∧ z.2 ≤ 12+20*Time.width n := by
  obtain ⟨f,valid,support,rfl⟩ := h
  obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero occupied
  obtain ⟨i,hi,ok⟩ := bag_iff.mp hx
  have pos : 0 < f i := by omega
  obtain ⟨top,ready,price⟩ := valid.pop_min hi pos
  let j := (pop q).1.2.2
  have low := top.hit (hi.trans_le (fits n)) pos
  have jpos : 0 < f j := low.2.1
  have eq : f j = (pop q).1.2.1 := low.2.2.1
  have hj : j < n := lt_of_not_ge fun le => jpos.ne' (support _ le)
  refine ⟨bag n (changeAt f j 0),⟨_,ready,support.clear j,rfl⟩,?_,?_,price⟩
  · have erase := change_balance (f := f) hj 0
    rw [entry_zero,add_zero,entry,ite_eq_right jpos.ne',eq,add_comm,Multiset.singleton_add] at erase
    exact erase.symm
  intro v hv
  obtain ⟨k,hk,ke⟩ := bag_iff.mp hv
  have fkey : f k = v+1 := by
    unfold changeAt at ke
    split at ke
    · contradiction
    exact ke
  have := (top.2 k (hk.trans_le (fits n)) (by omega)).2
  omega

end GMP.Search.Tournament

