import Rank2.Priority.Delete
import Rank2.Prime.ExponentBorder

/-! An equivalent description of the recovered set directly in terms
of the monomials of the maximal minors of the original pencil. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Pencil
variable {n p m r : ℕ} {K : Type} [Field K] {a : Data n p m K} {s t : Support m}
attribute [local irreducible] rank

theorem Witness.rank_le (h : Witness a r s) : r ≤ rank a s := by
  obtain ⟨I,J,d,hc,hs⟩ := h
  have h₁ := (coeff_minor_ne a (Support.le_all s) I J d).mpr ⟨fun i hi => (hs i).mp hi,hc⟩
  unfold rank
  exact minor_le_fracRank (A := symbolic a s) (i := I) (j := J) (ne_of_coeff h₁)

theorem Witness.realized (h : Witness a r s) :
    ∃ (I : Fin r ↪ Fin n) (J : Fin r ↪ Fin p) (d : Degree m),
      (minor a (Support.all m) I J).coeff d ≠ 0 ∧
      (∀ i, d i ≤ 2) ∧ ∀ i, d i ≠ 0 ↔ s i = true := by
  obtain ⟨I,J,d,hc,hs⟩ := h
  have hd := (Exponent.reciprocal a _ I J).bound hc
  have he := ne_of_coeff hc
  unfold minor at he
  have hI : Function.Injective I := by
    intro i j e
    by_contra hne
    exact he (Matrix.det_zero_of_row_eq hne (funext fun k => by simp [Matrix.submatrix_apply,e]))
  have hJ : Function.Injective J := by
    intro i j e
    by_contra hne
    exact he (Matrix.det_zero_of_column_eq hne (fun k => by simp [Matrix.submatrix_apply,e]))
  exact ⟨⟨I,hI⟩,⟨J,hJ⟩,d,hc,fun i => hd i,fun i => Finsupp.mem_support_iff.symm.trans (hs i)⟩

theorem First.least_witness (h : First a s) (ht : Witness a (rank a (Support.all m)) t) :
    Support.Precedes s t :=
  h.least (le_antisymm (rank_mono a (Support.le_all _)) ht.rank_le)

theorem first_iff_witness :
    First a s ↔ Witness a (rank a (Support.all m)) s ∧
      ∀ t, Witness a (rank a (Support.all m)) t → Support.Precedes s t := by
  refine ⟨fun h => ⟨h.optimal.witness,fun _ => h.least_witness⟩,?_⟩
  rintro ⟨hs,h⟩
  have ht := first_fold a
  have he := (ht.least_witness hs).antisymm (h _ ht.optimal.witness)
  exact he ▸ ht

end Rank2.Pencil
