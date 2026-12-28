import GMP.Near.Bins.Access

/-!
# Meaning of a direct or singleton reference

A direct bin contains the occurrences not yet individualized.
A singleton represents its fixed occurrence. The lifetime of
the reference to that singleton is controlled by the queue.
-/

namespace GMP.Near.Bins

open GMP.Reduction.ArrayCode

def Occupies (z : Depot) (b j : ℕ) :=
  endpoint z b ≤ j ∧ j < endpoint z (b+1)

def Refers (x : Epoch) (b i : ℕ) :=
  ∃ j, Occupies x.1 b j ∧ atom x.1 j = i ∧ openAt x j

def representative (z : Depot) (b : ℕ) := atom z (endpoint z b)

variable {x : Epoch} {z : Depot} {b i j k : ℕ}

theorem Occupies.bound (m : Occupies z b j) (h : Stock z) (hb : b < totalBins z) :
    j < 2*length z :=
  (m.2.trans_le (h.mono hb)).trans_eq (end_all z)

theorem Occupies.hit (m : Occupies z b j) : Occupies z b (endpoint z b) :=
  ⟨le_rfl,m.1.trans_lt m.2⟩

theorem Refers.zero (h : Stock x.1) (m : Refers x 0 i) : False := by
  obtain ⟨j,⟨_,lt⟩,_⟩ := m
  rw [h.end_bin (Nat.zero_le _),h.grouped.index.zero] at lt
  omega

theorem Stock.block (h : Stock z) (hk : k < binCount z) (m : Occupies z (k+1) j) :
    j < length z ∧ Bins.atom z j < length z ∧ code (file z) z.1.2 (Bins.atom z j) = k := by
  obtain ⟨lo,hi⟩ := m
  rw [h.end_bin hk.le] at lo
  rw [h.end_bin hk] at hi
  have lt : j < length z := hi.trans_le (h.grouped.index.bound hk)
  rw [Bins.atom,ite_eq_left lt]
  exact ⟨lt,h.grouped.entry hk lo hi⟩

theorem refers_block (h : Correct x) (hk : k < binCount x.1) :
    Refers x (k+1) i ↔ i < length x.1 ∧
      code (file x.1) x.1.1.2 i = k ∧ ¬ Marked x i := by
  constructor
  · rintro ⟨j,m,rfl,free⟩
    obtain ⟨lt,valid,eq⟩ := h.1.block hk m
    exact ⟨valid,eq,free lt⟩
  rintro ⟨lt,eq,free⟩
  have range := h.1.grouped.inside lt
  have key : code x.1.1.1 x.1.1.2 i = k := eq
  rw [key] at range
  let j := Radix.position x.1.2.2 i
  have bound : j < length x.1 := h.1.grouped.perm.pos_lt lt
  have get : atom x.1 j = i := by
    rw [atom,ite_eq_left bound]
    exact h.1.grouped.perm.get_pos lt
  refine ⟨j,?_,get,fun _ => get.symm ▸ free⟩
  rw [Occupies,h.1.end_bin hk.le,h.1.end_bin hk]
  exact range

theorem occupies_single (z : Depot) (i j : ℕ) :
    Occupies z (singleton z i) j ↔ j = length z+i := by
  rw [Occupies,end_single,show singleton z i+1 = singleton z (i+1) by unfold singleton; omega,
    end_single]
  omega

theorem refers_single (x : Epoch) (i j : ℕ) :
    Refers x (singleton x.1 j) i ↔ i = j := by
  have eq : atom x.1 (length x.1+j) = j := by
    rw [atom,ite_eq_right (by omega)]
    omega
  constructor
  · rintro ⟨t,hit,item,_⟩
    rwa [(occupies_single _ _ _).mp hit,eq,eq_comm] at item
  rintro rfl
  exact ⟨_,(occupies_single _ _ _).mpr rfl,eq,fun lt => (by omega : False).elim⟩

theorem Refers.agree (m : Refers x b i) (ok : Correct x) (lt : b < totalBins x.1) :
    i < length x.1 ∧ representative x.1 b < length x.1 ∧
      Agree x i (representative x.1 b) := by
  cases b with
  | zero => exact (m.zero ok.1).elim
  | succ k =>
    by_cases hk : k < binCount x.1
    · obtain ⟨valid,eq,free⟩ := (refers_block ok hk).mp m
      obtain ⟨j,hit,_⟩ := m
      obtain ⟨_,bound,same⟩ := ok.1.block hk hit.hit
      exact ⟨valid,bound,ok.agree valid bound (eq.trans same.symm) free⟩
    let r := k-binCount x.1
    have small : r < length x.1 := by unfold totalBins at lt; unfold r; omega
    have sing : k+1 = singleton x.1 r := by unfold singleton r; omega
    rw [sing] at m ⊢
    have item := (refers_single _ _ _).mp m
    have rep : representative x.1 (singleton x.1 r) = r := by
      rw [representative,end_single,atom,ite_eq_right (by omega)]
      omega
    rw [item,rep]
    exact ⟨small,small,Agree.refl _ _⟩

end GMP.Near.Bins
