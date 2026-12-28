import GMP.Stable.Layout

namespace GMP.Reduction.ArrayCode.Exact

open Cost

variable {n m : ℕ} (G : Instance (Fin n) (Fin m))

/-- The lift pays for one test per reduced label and three
additional events per selected label. -/
theorem lift_price (labels : Array ℕ) {bits : Array ℕ} {S : Finset (Fin m)}
    (h : Represents S bits) :
    (liftMask (labels,bits)).1.size = labels.size ∧
    (liftMask (labels,bits)).2 = 7 + 3*labels.size + 6*m + 3*S.card := by
  have size := (mark_spec (n := labels.size) (m := m) (accept := isMarked bits)
    (address := pickup labels) (c := 4) (fun _ _ => le_rfl)).1.size
  simp only [liftMask,Cost.bind,Cost.size,h.size]
  refine ⟨size,?_⟩
  rw [mark_cost _ _ _ _ 3 (fun _ _ => rfl),hits_marked h]
  omega

theorem export_price (a : Array ℕ) : (exportBits a).2 = 5 + 10*a.size := by
  simp only [exportBits,Cost.bind,size]
  rw [table_cost _ _ 3 (fun _ => rfl)]
  omega

theorem import_price (a : Array Bool) : (importBits a).2 = 5 + 9*a.size := by
  have h (i) : (toIndex a i).2 = 2 := choice_price _ _ _ (c := 0) rfl rfl
  simp only [importBits,Cost.bind,size]
  rw [tab_cost _ _ _ h]
  omega

end GMP.Reduction.ArrayCode.Exact
