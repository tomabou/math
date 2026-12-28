import GMP.Panels.HarmonicWave
import GMP.Panels.PfNull
import GMP.Panels.Glyph

namespace GMP.Panels.Pf

open GMP.Graphic GMP.Search UMP.HI UMP.HI.Config Finset

variable {V : Type} [DecidableEq V] {c : Config V}
  {s t : State V Bit} {k : ℕ} {d : Step2 V} {b : V} {e : V × V}
  {M : V → V → Bit} {p : V → Physical.Code V} {f : V × V → V} {x y : V}
  {C E : V → Bit}

open scoped Classical

open UMP.HI.Reverse UMP.Frozen

variable [Fintype V] {U W X : Finset V} {base : V → Bool}


theorem inverse_column (bi : Bipartite base t.A) (reg : value t U ≠ 0) (mx : x ∈ U)
    (my : y ∈ U) : Harmonic.face t (co t (U.erase x)) y = atom x y := by
  by_cases eq : x = y
  · subst y
    rw [atom,ite_eq_left rfl,← nonzero _ reg,expand bi mx]
    unfold Harmonic.face
    have eq : ∑ y, contact t x y * co t (U.erase x) y =
        ∑ y ∈ U.erase x, contact t x y * co t (U.erase x) y :=
      (sum_subset (subset_univ _) (fun y _ off => by simp [off])).symm
    rw [eq]
    exact sum_congr rfl fun y mem => by rw [co,ite_eq_left mem]; rfl
  rw [atom,ite_eq_right eq]
  exact null_all bi (mem_erase.mpr ⟨Ne.symm eq,my⟩)

noncomputable def response (t : State V Bit) (U : Finset V) (C : V → Bit) (y : V) :=
  ∑ x ∈ U, C x * co t (U.erase x) y

theorem response_here (nz : response t U C y ≠ 0) : y ∈ U := by
  obtain ⟨_,_,e⟩ := exists_ne_zero_of_sum_ne_zero nz
  exact mem_of_mem_erase (exposed (right_ne_zero_of_mul e)).1

theorem response_image (bi : Bipartite base t.A) (reg : value t U ≠ 0)
    (C : V → Bit) (my : y ∈ U) : Harmonic.face t (response t U C) y = C y := by
  unfold Harmonic.face response
  simp only [mul_sum]
  rw [sum_comm]
  have term (x : V) (m : x ∈ U) :
      ∑ z, contact t y z * (C x * co t (U.erase x) z) = C x * atom x y := by
    rw [← inverse_column bi reg m my,Harmonic.face,mul_sum]
    exact sum_congr rfl fun _ _ => by ac_rfl
  rw [sum_congr rfl term]
  simp [atom,my]

end GMP.Panels.Pf

