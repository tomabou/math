import GMP.Time.Search.Enlarge

/-!
# Nonoverlap of the live segments of the flat arena

Only a growing vector may move. Its whole new segment starts after
all previous reservations, so all other reads are unchanged.
-/

namespace GMP.Search.Arena

structure Safe (s : Store) : Prop where
  room : ∀ i, count s i ≤ cap s i
  slack : ∀ i, cap s i ≤ 2*count s i
  extent : ∀ i, base s i + cap s i ≤ s.2.size
  apart : ∀ i j, i ≠ j → ∀ u < cap s i, ∀ v < cap s j, base s i+u ≠ base s j+v

theorem empty_header (N i : ℕ) : header (empty N).1 i = (0,0,0) := by
  rw [empty_eq]
  simp only [header,Array.getElem?_replicate]
  split <;> rfl

theorem empty_safe (N : ℕ) : Safe (empty N).1 := by
  constructor <;> simp [base,count,cap,empty_header]

variable {s : Store} {i j u v : ℕ}

theorem row_short (h : count s i < cap s i) : row s i = (header s i,s.2) :=
  ite_eq_left h

theorem row_full (h : ¬count s i < cap s i) :
    row s i = ((s.2.size,count s i,2*cap s i+1),grown s.2 (base s i) (2*cap s i+1)) :=
  ite_eq_right h

theorem row_count (s : Store) (i : ℕ) : (row s i).1.2.1 = count s i := by
  by_cases h : count s i < cap s i
  · rw [row_short h]; rfl
  rw [row_full h]

theorem row_length (s : Store) (i : ℕ) : s.2.size ≤ (row s i).2.size := by
  by_cases h : count s i < cap s i
  · rw [row_short h]
  rw [row_full h,grown_size]
  omega

theorem row_old (s : Store) (i j : ℕ) (hj : j < s.2.size) : (row s i).2[j]? = s.2[j]? := by
  by_cases h : count s i < cap s i
  · rw [row_short h]
  rw [row_full h,grown_keep _ _ _ _ hj]

theorem Safe.row_room (a : Safe s) (i : ℕ) :
    count s i < (row s i).1.2.2 ∧ (row s i).1.2.2 ≤ 2*(count s i+1) ∧
    (row s i).1.1 + (row s i).1.2.2 ≤ (row s i).2.size := by
  by_cases h : count s i < cap s i
  · rw [row_short h]
    exact ⟨h,(a.slack i).trans (by omega),a.extent i⟩
  have := a.room i
  rw [row_full h,grown_size]
  dsimp only
  omega

theorem Safe.row_keep (a : Safe s) (hu : u < count s i) :
    (row s i).2[(row s i).1.1+u]? = s.2[base s i+u]? := by
  by_cases h : count s i < cap s i
  · rw [row_short h]; rfl
  have := a.room i
  have := a.extent i
  rw [row_full h]
  exact grown_copy _ _ _ _ (by omega) (by omega)

theorem Safe.row_apart (a : Safe s) (diff : i ≠ j) (hu : u < (row s i).1.2.2)
    (hv : v < cap s j) : (row s i).1.1+u ≠ base s j+v := by
  by_cases h : count s i < cap s i
  · rw [row_short h] at hu ⊢
    exact a.apart i j diff u hu v hv
  rw [row_full h]
  have := a.extent j
  dsimp only
  omega

theorem put_size (s : Store) (i x : ℕ) : (put s i x).1.size = s.1.size :=
  Array.size_setIfInBounds ..

theorem put_extent (s : Store) (i x : ℕ) : (put s i x).2.size = (row s i).2.size :=
  Array.size_setIfInBounds ..

variable {x : ℕ}

theorem put_row (hi : i < s.1.size) (x : ℕ) :
    header (put s i x) i = ((row s i).1.1,count s i+1,(row s i).1.2.2) := by
  simp [header,put,insert,hi,row_count]

theorem put_else (ne : j ≠ i) (x : ℕ) :
    header (put s i x) j = header s j := by
  simp [header,put,insert,Ne.symm ne]

theorem Safe.put_safe (a : Safe s) (hi : i < s.1.size) (x : ℕ) : Safe (put s i x) := by
  obtain ⟨size,slack,endAt⟩ := a.row_room i
  constructor
  · intro j
    by_cases h : j = i
    · subst j; rw [count,cap,put_row hi]; exact size
    · rw [count,cap,put_else h]; exact a.room _
  · intro j
    by_cases h : j = i
    · subst j; rw [count,cap,put_row hi]; exact slack
    · rw [count,cap,put_else h]; exact a.slack _
  · intro j
    rw [put_extent]
    by_cases h : j = i
    · subst j; rw [base,cap,put_row hi]; exact endAt
    · rw [base,cap,put_else h]; exact (a.extent j).trans (row_length s i)
  · intro j k ne u hu v hv
    unfold base; unfold cap at hu hv
    by_cases ej : j = i
    · subst j
      rw [put_row hi] at hu ⊢
      rw [put_else (Ne.symm ne)] at hv ⊢
      exact a.row_apart ne hu hv
    rw [put_else ej] at hu ⊢
    by_cases ek : k = i
    · subst k
      rw [put_row hi] at hv ⊢
      exact Ne.symm (a.row_apart (Ne.symm ej) hv hu)
    rw [put_else ek] at hv ⊢
    exact a.apart _ _ ne u hu v hv

end GMP.Search.Arena
