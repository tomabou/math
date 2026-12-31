import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! The only geometric step in elimination of one variable. A test for
a root avoiding a prescribed polynomial requires just one divisibility
test. Repeated roots, including inseparable ones, are allowed. -/
set_option autoImplicit false
namespace Rank2.Synth.Eliminate
open Polynomial

variable {K : Type} [Field K] [IsAlgClosed K] {f g : K[X]}

theorem free_iff (g : K[X]) : (∃ z, g.eval z ≠ 0) ↔ g ≠ 0 := by
  constructor
  · rintro ⟨z,h⟩ rfl
    exact h eval_zero
  · intro h
    by_contra! hn
    exact h (Polynomial.funext fun z => by simpa using hn z)

theorem divides_power (hf : f ≠ 0)
    (h : ∀ z, f.eval z = 0 → g.eval z = 0) : f ∣ g^f.natDegree := by
  have hs := IsAlgClosed.splits f
  have hc : IsUnit (C f.leadingCoeff : K[X]) :=
    (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hf)).map C
  have hm := Multiset.prod_dvd_prod_of_dvd (S := f.roots)
    (fun z => X - C z) (fun _ => g)
    (fun z hz => dvd_iff_isRoot.mpr (h z (isRoot_of_mem_roots hz)))
  rw [Multiset.map_const',Multiset.prod_replicate,← hs.natDegree_eq_card_roots] at hm
  apply dvd_trans _ hm
  obtain ⟨a,ha⟩ := hc.exists_right_inv
  refine ⟨a,?_⟩
  calc
    _ = C f.leadingCoeff * (f.roots.map (fun z => X - C z)).prod * a := by
      rw [mul_right_comm,ha,one_mul]
    _ = _ := by rw [← hs.eq_prod_roots]

theorem root_iff (hf : f ≠ 0) :
    (∃ z, f.eval z = 0 ∧ g.eval z ≠ 0) ↔ ¬ f ∣ g^f.natDegree := by
  constructor
  · rintro ⟨z,hz,hg⟩ hd
    have hh := eval_eq_zero_of_dvd_of_eval_eq_zero hd hz
    rw [eval_pow] at hh
    exact (pow_ne_zero _ hg) hh
  · intro h
    by_contra! hn
    exact h (divides_power hf hn)

end Rank2.Synth.Eliminate
