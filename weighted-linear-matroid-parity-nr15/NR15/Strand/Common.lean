import NR15.Strand.Values
import NR15.Strand.Pair
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Strand

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Repair.Actual.Middle NR53.Wedge NR15.Ridge Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n t d k H : ℕ} {root a : Fin n → Fin n}
  {h : Fin n → Pile F} {i j l m : Fin n} {L : Set (Fin n)}
  {K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {u : Fin n → Fin n → F} {p : Fin n → ℤ} {χ : Fin n → Bool}
  {c c' : Deck F n} {f : Set (Fin n) → ℕ} {P : Mouth.Scale}

theorem subset (a : Nested c root) (v : Binary root)
    (g : ∀ j, root j ≠ root i → Reach.share j c' i ≤ Reach.share j c i)
    (e : 2 < #(cluster c' i t).toFinset) : cluster c' i t ⊆ cluster c i t := by
  have y : ∃ m ∈ cluster c' i t, root m ≠ root i := by
    by_contra! u
    exact (not_lt.mpr (binary (i:=i) v (fun j e => (u j e).symm))) e
  obtain ⟨m,w,l⟩ := y
  have s : m ∈ cluster c i t := lt_of_lt_of_le w (g _ l)
  have b : t < span c i (high c i) := by
    by_contra! z
    rw [empty z] at s
    exact s
  obtain ⟨d,r,o⟩ := duration_lt a b
  intro j z
  by_cases u : root j = root i
  · rw [o]
    exact a.pair _ _ r.le _ u.symm
  exact lt_of_lt_of_le z (g _ u)

structure Rated (P : Mouth.Scale) (f : Set (Fin n) → ℕ) : Prop where
  light : ∀ L, Mouth.mass P L ≤ P.2.2 → f L = 0
  mono : Monotone f

theorem compare (b : Nested c root) (b' : Nested c' root) (v : Binary root) (w : Enough P)
    (s : Rated P f) (g : ∀ j, root j ≠ root i → Reach.share j c' i ≤ Reach.share j c i) :
    Meter.value f c' i ≤ Meter.value f c i := by
  have h := s.light ∅ (small w (by simp))
  rw [integral b' h (le_max_left _ (span c i (high c i))),
    integral b h (le_max_right (span c' i (high c' i)) _)]
  apply sum_le_sum
  intro t _
  by_cases l : 2 < #(cluster c' i t).toFinset
  · exact s.mono (subset b v g l)
  rw [s.light _ (small w (le_of_not_gt l))]
  exact Nat.zero_le _


end NR15.Strand
