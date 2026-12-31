import NR53.ReserveCost
import NR53.Front

/-! Scan the actual adjacency array. Score zero means absent. The same fold returns both the earliest contact and the list of all nonzero contacts. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j r s t l h : ℕ}

open Front
variable {d : Ids} {f : ℕ → ℕ}

abbrev Reply := (ℕ × ℕ) × Ids

def occurs (d : Ids) (j : ℕ) := ∃ l < d.1, d.2 l = j

def record (a : Reply) (j t : ℕ) : Reply :=
  if t = 0 then a else
    (if a.1.1 = 0 then (t,j) else if t < a.1.1 then (t,j) else a.1,pushId j a.2)

def run (d : Ids) (f : ℕ → ℕ) : ℕ → Reply :=
  scan ((0,0),0,fun _ => 0) (fun k a => record a (d.2 k) (f (d.2 k)))

def sweep (d : Ids) (f : ℕ → ℕ) := run d f d.1

theorem occurs_push : occurs (pushId i d) j ↔ occurs d j ∨ i = j := by
  simp only [occurs,pushId,Nat.exists_lt_succ_right,store_same]
  exact or_congr (exists_congr fun k => and_congr_right fun h => by
    rw [store_other _ _ h.ne]) Iff.rfl

theorem record_occurs (a : Reply) :
    occurs (record a i t).2 j ↔ occurs a.2 j ∨ i = j ∧ t ≠ 0 := by
  by_cases e : t = 0
  · simp [record,e]
  · simp [record,e,occurs_push]

theorem run_occurs (d : Ids) (f : ℕ → ℕ) (k j : ℕ) :
    occurs (run d f k).2 j ↔ (∃ l < k, d.2 l = j) ∧ f j ≠ 0 := by
  induction k with
  | zero => simp [run,scan,occurs]
  | succ k ih =>
    change occurs (record (run d f k) (d.2 k) (f (d.2 k))).2 j ↔ _
    rw [record_occurs,ih,Nat.exists_lt_succ_right,or_and_right]
    by_cases e : d.2 k = j
    · rw [e]
    · simp only [e,false_and]

theorem run_length (d : Ids) (f : ℕ → ℕ) (k : ℕ) : (run d f k).2.1 ≤ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    change (record (run d f k) (d.2 k) (f (d.2 k))).2.1 ≤ _
    rw [record];split
    · exact ih.trans (Nat.le_succ _)
    · exact Nat.succ_le_succ ih

theorem sweep_occurs : occurs (sweep d f).2 j ↔ occurs d j ∧ f j ≠ 0 :=
  run_occurs .. 
theorem sweep_length : (sweep d f).2.1 ≤ d.1 := run_length ..

end NR53.Reserve
