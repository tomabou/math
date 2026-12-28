import GMP.Ownership.Layout

/-! # Correspondence between payload cells and nested names -/

namespace GMP.Execution.Ownership

open Bundle ScalarTrace

variable {F X : Type} {P : X → Bundle → Prop} {p : Layout F X}
  {u r l : Bundle} {a : Array X} {x : X} {i : ℕ}

theorem Rows.push (h : Rows P a r) (v : P x u) :
    Rows P (a.push x) (change a.size r u) := by
  constructor
  · intro j hj
    have hj' : j < a.size+1 := by simpa only [Array.size_push] using hj
    by_cases eq : j = a.size
    · subst j
      rw [row_change,ite_eq_left rfl,Array.getElem_push_eq]
      exact v
    have lt : j < a.size := by omega
    rw [row_change,ite_eq_right eq,Array.getElem_push_lt lt]
    exact h.cell j lt
  intro j hj
  rw [Array.size_push] at hj
  rw [row_change,ite_eq_right (show j ≠ a.size by omega)]
  exact h.past j (by omega)

theorem Rows.replace (h : Rows P a r) (lt : i < a.size) (v : P x u) :
    Rows P (a.set i x lt) (change i r u) := by
  constructor
  · intro j hj
    rw [row_change,Array.getElem_set]
    by_cases eq : j = i
    · subst j
      simpa using v
    simp only [eq,Ne.symm eq,ite_false]
    exact h.cell j (by simpa only [Array.size_set] using hj)
  intro j hj
  rw [Array.size_set] at hj
  rw [row_change,ite_eq_right (show j ≠ i by omega)]
  exact h.past j hj

namespace Layout

theorem Fits.add (d : Format F true X)
    (arr : Fits (.table p) a l) (v : Fits p x u) :
    Fits (.table p) (ScalarTrace.extend d (a,x)).1 (Bundle.append a.size l u) := by
  obtain ⟨k,r,rfl,h⟩ := arr
  simp only [ScalarTrace.extend,Format.access_eq,Bundle.append]
  exact ⟨k,_,rfl,h.push v⟩

/-- An append overwrites no owned name. The new index was unoccupied. -/
theorem Fits.append_count (arr : Fits (.table p) a l) (j : ℕ) (u : Bundle) :
    count j (Bundle.append a.size l u) = count j l + count j u := by
  obtain ⟨k,r,rfl,h⟩ := arr
  exact Bundle.append_exact j _ _ _ _ (h.past _ le_rfl)

theorem Fits.swap (d : Format F true X) (i : ℕ)
    (arr : Fits (.table p) a l) (v : Fits p x u) :
    Fits (.pair (.table p) p) (ScalarTrace.replace d (i,a,x)).1
      (Bundle.exchange i a.size l u) := by
  obtain ⟨k,r,rfl,h⟩ := arr
  by_cases lt : i < a.size
  · simp only [ScalarTrace.replace,dite_eq_left lt,Format.access_eq,Bundle.exchange,ite_eq_left lt]
    have new : Fits (.table p) (a.set i x lt) (.header k (change i r u)) :=
      ⟨k,_,rfl,h.replace lt v⟩
    exact new.pair (h.cell i lt)
  simp only [ScalarTrace.replace,lt,Bundle.exchange,ite_false]
  have old : Fits (.table p) a (.header k r) := ⟨_,_,rfl,h⟩
  exact old.pair v

end Layout
end GMP.Execution.Ownership
