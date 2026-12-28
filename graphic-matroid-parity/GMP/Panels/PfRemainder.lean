import GMP.Panels.PfSolve

namespace GMP.Panels.Pf

open GMP.Graphic GMP.Search UMP.HI UMP.HI.Config Finset

variable {V : Type} [DecidableEq V] {c : Config V}
  {s t : State V Bit} {k : ℕ} {d : Step2 V} {b : V} {e : V × V}
  {M : V → V → Bit} {p : V → Physical.Code V} {f : V × V → V} {x y : V}
  {C E : V → Bit}

open scoped Classical

open UMP.HI.Reverse UMP.Frozen

variable [Fintype V] {U W X : Finset V} {base : V → Bool}


theorem remainder (bi : Bipartite base t.A) (reg : value t U ≠ 0)
    (here : ∀ x, C x ≠ 0 → x ∈ U) (nz : C x ≠ 0) :
    ∃ y ∈ U.erase x, Harmonic.face t C y ≠ 0 ∧
      HasCover t.A ((U.erase x).erase y) := by
  have mx := here _ nz
  have eq : ∑ y, C y * Harmonic.face t (co t (U.erase x)) y = C x := by
    rw [sum_eq_single x]
    · rw [inverse_column bi reg mx mx,atom,ite_eq_left rfl,mul_one]
    · intro y _ diff
      by_cases e : C y = 0
      · exact mul_eq_zero_of_left e _
      rw [inverse_column bi reg mx (here _ e),atom,ite_eq_right (Ne.symm diff),mul_zero]
    simp
  rw [Harmonic.symmetric] at eq
  obtain ⟨y,_,hit⟩ := exists_ne_zero_of_sum_ne_zero (eq.symm ▸ nz :
    ∑ y, co t (U.erase x) y * Harmonic.face t C y ≠ 0)
  have p := exposed (left_ne_zero_of_mul hit)
  exact ⟨y,p.1,right_ne_zero_of_mul hit,p.2⟩

end GMP.Panels.Pf

