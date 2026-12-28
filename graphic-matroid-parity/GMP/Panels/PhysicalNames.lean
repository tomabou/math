import GMP.Panels.PhysicalNull

namespace GMP.Panels

open GMP.Graphic GMP.Search UMP.HI UMP.HI.Config Finset

variable {V : Type} [DecidableEq V] {c : Config V}
  {s t : State V Bit} {k : ℕ} {d : Step2 V} {b : V} {e : V × V}
  {M : V → V → Bit} {p : V → Physical.Code V} {f : V × V → V} {x y : V}

open scoped Classical

/-- The original unit associated with a real endpoint or auxiliary bud. -/
noncomputable def originalName (s : State V Bit) (f : V × V → V) (x : V) : V :=
  if ht : ∃ e ∈ s.dummy, e.2 = x then f ht.choose else x

theorem original_bud (walls : TipWalls s) (me : e ∈ s.dummy) (f : V × V → V) :
    originalName s f e.2 = f e := by
  have ht : ∃ d ∈ s.dummy, d.2 = e.2 := ⟨e,me,rfl⟩
  rw [originalName,dite_eq_left ht]
  exact congrArg f (walls.unique _ ht.choose_spec.1 _ me ht.choose_spec.2)

theorem original_real (no : ¬OnDummy s x) (f : V × V → V) :
    originalName s f x = x := by
  rw [originalName,dite_eq_right]
  rintro ⟨e,me,rfl⟩
  exact no ⟨e,me,Or.inr rfl⟩

variable [Fintype V]

theorem Charted.expand (h : Charted c s p f) (q : V → Bit)
    (inc : ∀ x, q x ≠ 0 → s.known x = true ∨ c.real x = true) (a : V) :
    ∑ x, q x * glyph (p x) a =
      (∑ x, q x * (if c.real x then atom x a else 0)) +
      ∑ e ∈ s.dummy, (∑ x, Physical.bit s.A e.1 x * q x) * atom (f e) a := by
  simp_rw [sum_mul]
  rw [sum_comm (s := s.dummy), ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases nz : q x = 0
  · simp [nz]
  rw [h.coordinates _ (inc _ nz),mul_add,mul_sum]
  congr 1
  apply sum_congr rfl
  intro e _
  ring

end GMP.Panels
