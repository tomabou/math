import NR15.Strand.Interval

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

theorem sum_eq (a : Nested c root) (f : Set (Fin n) → ℕ) (e : k ≤ high c i) :
    ∑ d ∈ range k, Meter.bill f c i d =
    ∑ t ∈ range (span c i k), f (cluster c i t) := by
  induction k with
  | zero => simp [span]
  | succ k ih =>
    rw [sum_range_succ,span_succ,sum_range_add,ih (Nat.le_of_succ_le e)]
    congr 1
    calc
      _ = ∑ _x ∈ range (duration (c.pole i) k), f (zone c k i) := by
        simp [Meter.bill]
      _ = _ := by
        apply sum_congr rfl
        intro t m
        rw [slice a (show k < high c i from e) (Nat.le_add_right _ _)
          (by rw [span_succ];exact Nat.add_lt_add_left (mem_range.mp m) _)]

theorem empty (b : span c i (high c i) ≤ t) : cluster c i t = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro j e
  apply Nat.not_lt.mpr (le_trans (b:=span c i (high c i)) ?_ b) e
  unfold Reach.share Meter.value span
  apply sum_le_sum
  intro d _
  by_cases v : j ∈ zone c d i <;> simp [Meter.bill,Balance.flag,v]

theorem integral (a : Nested c root) (w : f ∅ = 0) (b : span c i (high c i) ≤ H) :
    Meter.value f c i = ∑ t ∈ range H, f (cluster c i t) := by
  rw [Meter.value,sum_eq a f le_rfl]
  apply sum_subset (range_mono b)
  intro t _ e
  rw [empty (Nat.le_of_not_gt (mt mem_range.mpr e)),w]

theorem duration_lt (a : Nested c root) (v : t < span c i (high c i)) :
    ∃ d < high c i, cluster c i t = zone c d i := by
  let R := fun d => t < span c i (d+1)
  have w : ∃ d, R d := by
    cases k : high c i with
    | zero => rw [k] at v; simp [span] at v
    | succ d => exact ⟨d,by rwa [k] at v⟩
  have e := Nat.find_spec w
  have b : Nat.find w < high c i := by
    cases k : high c i with
    | zero => rw [k] at v; simp [span] at v
    | succ d => exact Nat.lt_succ_of_le (Nat.find_min' w (show R d from by rwa [k] at v))
  refine ⟨_,b,slice a b ?_ e⟩
  cases h : Nat.find w with
  | zero => simp [span]
  | succ d => exact le_of_not_gt (Nat.find_min w (show d < Nat.find w by omega))


end NR15.Strand
