import FastLDMI.Core.Cofactors
import LDMI.Support

/-! A regularity criterion valid in arbitrary characteristic. -/
open Finset LDMI
namespace FastLDMI.Pf
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]

theorem regular_iff {A : Mat V K} (a : Alt A) (s : Finset V) :
    Reg A s ↔ pf A s ≠ 0 := by
  constructor
  · induction s using Finset.strongInductionOn with
    | _ s ih =>
      intro hr
      by_cases hs : s.Nonempty
      · obtain ⟨x,hx⟩ := hs
        obtain ⟨y,hy,_,hreg⟩ := hr.edge_minor a hx
        have he : s \ {x,y} = (s.erase x).erase y := by ext; grind
        rw [he] at hreg
        have hy' := ih _ (Finset.ssubset_of_subset_of_ssubset (erase_subset ..)
          (erase_ssubset hx)) hreg
        intro hz
        have hm := mv_erase a hx
        rw [hz] at hm
        have hn := (mul_eq_zero.mp hm).resolve_left (sign_ne_zero _ _)
        have nul := cof_null a (s.erase x)
        have nn : Null A s (cof A (s.erase x)) := by
          refine ⟨nul.1.mono (erase_subset ..), ?_⟩
          intro i hi
          by_cases e : i = x
          · exact e.symm ▸ hn
          · exact nul.2 _ (mem_erase.mpr ⟨e,hi⟩)
        have e := hr _ nn y
        simp [cof, del, hy, sign_ne_zero, hy'] at e
      · rw [not_nonempty_iff_eq_empty.mp hs, pf_empty]
        exact one_ne_zero
  · intro h v hv x
    by_cases hx : x ∈ s
    · let u := cof A (s.erase x)
      have hn : mv A u x ≠ 0 :=
        (mul_ne_zero_iff.mp (ne_of_eq_of_ne (mv_erase a hx) h)).2
      have nul := cof_null a (s.erase x)
      have he := a.orth_zero (nul.1.mono (erase_subset ..)) hv.2
      rw [sum_eq_single_of_mem x (mem_univ _)] at he
      · exact (mul_eq_zero.mp he).resolve_right hn
      intro i _ hix
      by_cases hi : i ∈ s
      · exact mul_eq_zero_of_right _ (nul.2 _ (mem_erase.mpr ⟨hix,hi⟩))
      · rw [hv.1 _ hi, zero_mul]
    · exact hv.1 x hx

end
end FastLDMI.Pf
