import GMP.Time.Search.Segments
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals

/-!
# What an arena append does to the live records

The potential of an empty vector is zero. It is at least twenty
operations per old entry when a vector fills. This pays for relocation.
-/

namespace GMP.Search.Arena

variable {s : Store} {i j k N : ℕ} {L R : ℕ → List ℕ}

theorem Safe.fresh (a : Safe s) (hi : i < s.1.size) (x : ℕ) :
    record (put s i x) i (count s i) = x := by
  obtain ⟨room,_,endAt⟩ := a.row_room i
  have inside : (row s i).1.1+count s i < (row s i).2.size := by omega
  rw [record,base,put_row hi]
  simp [put,insert,row_count,inside]

theorem Safe.old (a : Safe s) (hi : i < s.1.size) (x : ℕ) (hk : k < count s j) :
    record (put s i x) j k = record s j k := by
  rw [record,base]
  by_cases eq : j = i
  · subst j
    rw [put_row hi]
    simp [put,insert,row_count,show count s i ≠ k by omega,a.row_keep hk,record]
  rw [put_else eq]
  have cap := a.room j
  have ext := a.extent j
  have lt := (a.row_room i).1
  have diff := a.row_apart (Ne.symm eq) lt (hk.trans_le cap)
  change (((row s i).2.setIfInBounds ((row s i).1.1+(row s i).1.2.1) x)[base s j+k]?).getD 0 = _
  simp [row_count,diff,row_old _ _ _ (show base s j+k < s.2.size by omega),record]

structure Holds (s : Store) (N : ℕ) (L : ℕ → List ℕ) : Prop where
  safe : Safe s
  size : s.1.size = N
  count_eq : ∀ i, count s i = (L i).length
  entry : ∀ i k, k < (L i).length → (L i)[k]? = some (record s i k)

theorem holds_empty (N : ℕ) : Holds (empty N).1 N (fun _ => []) := by
  refine ⟨empty_safe _,by simp [empty_eq],?_,by simp⟩
  simp [count,empty_header]

theorem Holds.append (a : Holds s N L) (hi : i < N) (x : ℕ)
    (eq : ∀ j, R j = if j = i then L j ++ [x] else L j) : Holds (put s i x) N R := by
  have valid : i < s.1.size := a.size.symm ▸ hi
  refine ⟨a.safe.put_safe valid x,(put_size ..).trans a.size,?_,?_⟩
  · intro j
    rw [eq,count]
    split
    · next e => subst j; simp [put_row valid,a.count_eq]
    · next ne => rw [put_else ne]; exact a.count_eq j
  intro j k hk
  by_cases old : k < (L j).length
  · rw [a.safe.old valid x (by rwa [a.count_eq]),eq]
    split
    · rw [List.getElem?_append_left old,a.entry _ _ old]
    · exact a.entry _ _ old
  rw [eq] at hk ⊢
  split at hk
  · next e =>
    subst j
    have hit : k = count s i := by rw [a.count_eq]; simp at hk; omega
    rw [ite_eq_left rfl,hit,a.safe.fresh valid,a.count_eq,List.getElem?_append_right
      (le_refl _),Nat.sub_self]
    rfl
  contradiction

def credit (s : Store) (i : ℕ) := 20 * (2*count s i - cap s i)

def potential (s : Store) := ∑ j ∈ Finset.range s.1.size, credit s j

theorem empty_potential (N : ℕ) : potential (empty N).1 = 0 := by
  simp [potential,credit,cap,count,empty_header]

theorem Safe.update (a : Safe s) (hi : i < s.1.size) (x : ℕ) :
    (add (s,i,x)).2 + credit (put s i x) i ≤ 71 + credit s i := by
  have room := a.room i
  have slack := a.slack i
  rw [credit,count,cap,put_row hi,add_spec]
  unfold credit
  by_cases h : count s i < cap s i
  · rw [row_short h,ite_eq_left h]
    change 13 + 20*(2*(count s i+1)-cap s i) ≤ 71+20*(2*count s i-cap s i)
    omega
  rw [row_full h,ite_eq_right h]
  dsimp only
  omega

theorem Safe.charge (a : Safe s) (hi : i < s.1.size) (x : ℕ) :
    (add (s,i,x)).2 + potential (put s i x) ≤ 71 + potential s := by
  have mem := Finset.mem_range.mpr hi
  rw [potential,put_size,potential,← Finset.add_sum_erase _ _ mem,
    ← Finset.add_sum_erase _ (credit s) mem]
  have rest : ∑ j ∈ (Finset.range s.1.size).erase i, credit (put s i x) j =
      ∑ j ∈ (Finset.range s.1.size).erase i, credit s j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [credit,count,cap,put_else (Finset.mem_erase.mp hj).1]
    rfl
  rw [rest,← add_assoc,← add_assoc]
  exact Nat.add_le_add_right (a.update hi x) _

end GMP.Search.Arena
