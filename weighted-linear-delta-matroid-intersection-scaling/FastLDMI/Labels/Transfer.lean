import FastLDMI.Labels.Storage
import FastLDMI.Labels.Determinant

/-! Transport of both the answer and its execution record. -/

namespace FastLDMI.Labels
open LDMI Finset
open scoped symmDiff

variable {K : Type} {V X Y : Type*} {n x y : ℕ}

namespace Indexing

variable (e : Indexing n x y V X Y) {T : Type*}
  {R : LDMI.Result n x y → T → Prop}

/-- Interpret the indexed answer of an existing run, retaining the very same
trace, cost or other observation. This relation does not modify the run. -/
def lift (run : LDMI.Result n x y → T → Prop) (u : Result V X Y) (t : T) : Prop :=
  ∃ s, run s t ∧ e.answer s = u

theorem lift_iff (s : LDMI.Result n x y) (t : T) :
    e.lift R (e.answer s) t ↔ R s t := by
  simp [lift]

theorem unique_iff :
    (∃! o : LDMI.Result n x y × T, R o.1 o.2) ↔
      ∃! o : Result V X Y × T, e.lift R o.1 o.2 :=
  (e.answer.prodCongr (Equiv.refl T)).existsUnique_congr fun o =>
    (e.lift_iff o.1 o.2).symm

variable [Field K] {J : IntegerInput V X Y K} {P : ℕ → ℕ → T → Prop}

/-- P can inspect the entire record. Its two size parameters are the
dimension bound and the largest magnitude of an input weight. -/
theorem transfer
    (h : (∃! o : LDMI.Result n x y × T, R o.1 o.2) ∧
      ∀ s t, R s t → FastLDMI.IntegerSpec (e.encode J) s ∧
        P (LDMI.inputSize n x y) (FastLDMI.maxWeight (e.encode J)) t) :
    (∃! o : Result V X Y × T, e.lift R o.1 o.2) ∧
      ∀ s t, e.lift R s t → IntegerSpec J s ∧
        P (inputSize V X Y) (maxWeight J) t := by
  refine ⟨e.unique_iff.mp h.1, ?_⟩
  rintro _ t ⟨s, run, rfl⟩
  obtain ⟨ok, bound⟩ := h.2 s t run
  rw [e.size_eq, e.maxWeight_eq] at bound
  exact ⟨(e.spec_iff J s).mp ok, bound⟩

/-- Use the array instance already in memory, given only its cellwise
representation relation and a correctness theorem for this instance. -/
theorem transfer_stored {A : FastLDMI.IntegerInput n x y K}
    (a : e.Stores J A) (sk : IsSkew J)
    (h : FastLDMI.IsSkew A →
      (∃! o : LDMI.Result n x y × T, R o.1 o.2) ∧
      ∀ s t, R s t → FastLDMI.IntegerSpec A s ∧
        P (LDMI.inputSize n x y) (FastLDMI.maxWeight A) t) :
    (∃! o : Result V X Y × T, e.lift R o.1 o.2) ∧
      ∀ s t, e.lift R s t → IntegerSpec J s ∧
        P (inputSize V X Y) (maxWeight J) t := by
  rw [(e.stores_iff J A).mp a] at h
  exact e.transfer (h ((e.isSkew_iff J).mpr sk))

end Indexing

end FastLDMI.Labels
