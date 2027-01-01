import WLMI.PivotBits.Bounds
import WLMI.Algebra.NormalizeBound
import WLMI.Pairs.LeadingResponse

/-! # The second input stays a table of zero and unit columns

This includes singular minors and every unsuccessful random tape. In a
totalized pivot we can lose a row, but we introduce no new scalar.
-/
noncomputable section
namespace WLMI.ThreadBits.Digits
open Gauss
variable {K : Type} [Field K] {r n : ℕ} {A B D : Mat K r n}

def UnitColumns (A : Mat K r n) : Prop :=
  ∀ i e, A i e ≠ 0 → ∀ u, A u e = if u = i then 1 else 0

namespace UnitColumns

theorem partition (K : Type) [Field K] (n : ℕ) :
    UnitColumns (Matrix.of (Flag.partition K n)) := by
  intro i e h u
  simp only [Matrix.of_apply,Flag.partition] at *
  have he : i = (Flag.untag e).1 := by
    by_contra hn
    simp [hn] at h
  rw [he]

theorem table (h : UnitColumns A) (g : Height.Gauge K) (b : ℕ) : Height.Table g A b := by
  have ho := g.mono (Nat.zero_le b) g.one
  refine ⟨1,one_ne_zero,ho,fun i e => ?_⟩
  rw [one_mul]
  by_cases he : A i e = 0
  · rw [he]; exact g.zero _
  · rw [h i e he i,ite_eq_left rfl]; exact ho

theorem remove (h : UnitColumns A) (i : Fin r) (hB : ∀ u e,
    B u e = if u = i then 0 else A u e) : UnitColumns B := by
  intro v e hv u
  have hn : v ≠ i := by rintro rfl; simp [hB] at hv
  have ha : A v e ≠ 0 := by simpa [hB,hn] using hv
  rw [hB,h v e ha u]
  by_cases hu : u = i
  · simp [hu,hn.symm]
  · simp [hu]

theorem pivot (h : UnitColumns A) (i : Fin r) (e : Fin n) :
    UnitColumns (PivotBits.turn A i e) := by
  by_cases he : A i e = 0
  · apply h.remove i
    intro u f
    simp [PivotBits.turn,he]
  · have eq : PivotBits.turn A i e = A := by
      ext u f
      by_cases hu : u = i <;> simp [PivotBits.turn,h i e he,hu]
    rw [eq]
    exact h

theorem sweep (h : UnitColumns A) (i : Fin r) (e : Fin n) :
    UnitColumns (PivotBits.wipe A i e) := by
  by_cases he : A i e = 0
  · have eq : PivotBits.wipe A i e = A := by ext; simp [PivotBits.wipe,he]
    rw [eq]
    exact h
  · apply h.remove i
    intro u f
    by_cases hu : u = i <;> simp [PivotBits.wipe,h i e he,hu]

theorem trace (h : UnitColumns A) (p : PivotBits.Trace A B) : UnitColumns B := by
  induction p with
  | start => exact h
  | pivot _ i e _ ih | vanish _ i e _ ih => exact ih.pivot i e
  | residual _ i e ih => exact ih.sweep i e

end UnitColumns

theorem trace_trans (p : PivotBits.Trace A B) (q : PivotBits.Trace B D) :
    PivotBits.Trace A D := by
  induction q with
  | start => exact p
  | pivot _ i e h ih => exact ih.pivot i e h
  | vanish _ i e h ih => exact ih.vanish i e h
  | residual _ i e ih => exact ih.residual i e

end WLMI.ThreadBits.Digits
