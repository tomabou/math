import GMP.Queries.Ordered.Zones

/-!
# What to scan at a threshold

Search once for the threshold, then scan at most its chunk.
Repetition costs no more than a new cut, even if all its rows
have already left the graph. A singleton chunk never needs a scan.
-/

namespace GMP.Queries.Ordered

def start (t : Table) (a b H q : ℕ) :=
  rank t a + block t a b H (rank t q) * thick t a b H

def length (t : Table) (a b H q : ℕ) :=
  if 1 < thick t a b H then min (thick t a b H) (rank t b - start t a b H q) else 0

def Visited (t : Table) (a b H q i : ℕ) :=
  ∃ u < length t a b H q, i = start t a b H q + u

variable {t : Table} {a b H q i j : ℕ}

theorem scan_bound (t : Table) (a b H q : ℕ) :
    length t a b H q * H ≤ 2*total t a b := by
  unfold length
  split
  · next h => exact (Nat.mul_le_mul_right _ (min_le_left _ _)).trans (thick_bound t a b H h)
  · simp

theorem Visited.range (x : Visited t a b H q i) : rank t a ≤ i ∧ i < rank t b := by
  obtain ⟨u,l,rfl⟩ := x
  have e : rank t a ≤ start t a b H q := Nat.le_add_right _ _
  have b : u < rank t b - start t a b H q := by
    unfold length at l
    split at l
    · exact l.trans_le (min_le_right _ _)
    · omega
  omega

theorem Visited.small (x : Visited t a b H q i) (v : Valid t) : i < count t :=
  x.range.2.trans_le (v.bound _)

theorem cover_block (v : Valid t) (hi : i < count t) (hj : j < count t)
    (lo : a ≤ value t i) (lt : value t i < q) (ge : q ≤ value t j)
    (up : value t j < b)
    (same : name t a b H (value t i) = name t a b H (value t j)) :
    Visited t a b H q i ∧ Visited t a b H q j := by
  have l := (v.lt hi).not.mpr (not_lt.mpr lo)
  have m := (v.lt hi).mpr lt
  have n := (v.lt hj).not.mpr (not_lt.mpr ge)
  have r := (v.lt hj).mpr up
  have eq := v.same_chunk hi hj (lt.trans_le ge) same
  have left := block_mono t a b H m.le
  have right := block_mono t a b H (le_of_not_gt n)
  have t₁ : start t a b H q ≤ i := by
    have e : block t a b H (rank t q) = block t a b H i := by omega
    rw [start,e]
    have := Nat.div_mul_le_self (i - rank t a) (thick t a b H)
    unfold block
    omega
  have t₂ : j < start t a b H q + thick t a b H := by
    have e : block t a b H (rank t q) = block t a b H j := by omega
    rw [start,e]
    have k : j-rank t a < (block t a b H j + 1) * thick t a b H :=
      (Nat.div_lt_iff_lt_mul (thick_pos _ _ _ _)).mp (Nat.lt_succ_self _)
    rw [Nat.succ_mul] at k
    omega
  have two : 1 < thick t a b H := by omega
  unfold Visited length
  simp only [two,ite_true]
  exact ⟨⟨i-start t a b H q,by omega,by omega⟩,
    ⟨j-start t a b H q,by omega,by omega⟩⟩

end GMP.Queries.Ordered
