import LAElimination
import ModelIndex

/-!
# Deterministic rectangular linear algebra

A pass scans the residual in the fixed index order. A nonzero entry
gives the next pivot. If there is no such entry the state remains fixed.
The loop always makes exactly as many passes as there are columns.
-/

set_option autoImplicit false
noncomputable section
namespace BoundedRank.LA
open scoped Classical
open Matrix

variable {m n F : Type} [Field F] [Fintype m] [Fintype n]
  [DecidableEq m] [DecidableEq n] [Index m] [Index n] {d : ℕ}

def test (R : Matrix m n F) (p : m × n) : Option (m × n) :=
  if decide (R p.1 p.2 = 0) then none else some p

def seek (R : Matrix m n F) : Option (m × n) :=
  Index.scan (test R)

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
theorem seek_none {R : Matrix m n F} : seek R = none ↔ R = 0 := by
  rw [seek, Index.scan, List.findSome?_eq_none_iff]
  constructor
  · intro h
    ext i j
    simpa [test] using h (i,j) (Index.mem_enum (i,j))
  · rintro rfl p _
    simp [test]

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
theorem seek_some {R : Matrix m n F} {p : m × n} (h : seek R = some p) :
    R p.1 p.2 ≠ 0 := by
  unfold seek Index.scan at h
  obtain ⟨q,_,e⟩ := List.exists_of_findSome?_eq_some h
  by_cases hz : R q.1 q.2 = 0
  · simp [test,hz] at e
  · have eq : q = p := by simpa [test,hz] using e
    rwa [← eq]

def turn (M : Matrix m n F) (s : State m n F d) : State m n F d :=
  (seek (residual M s.G)).elim s (fun p => step M s p.1 p.2)

def solve (d : ℕ) (M : Matrix m n F) : State m n F d :=
  (turn M)^[Fintype.card n] (initial m n F d)

theorem progress (M : Matrix m n F) (d t : ℕ) :
    let s := (turn M)^[t] (initial m n F d)
    Good M s ∧ (s.k = t ∨ residual M s.G = 0) := by
  induction t with
  | zero => exact ⟨good_initial M d, Or.inl rfl⟩
  | succ t ih =>
    let s := (turn M)^[t] (initial m n F d)
    rw [Function.iterate_succ_apply']
    change Good M (turn M s) ∧ ((turn M s).k = t+1 ∨ residual M (turn M s).G = 0)
    change Good M s ∧ (s.k = t ∨ residual M s.G = 0) at ih
    unfold turn
    cases e : seek (residual M s.G) with
    | none => exact ⟨ih.1, Or.inr (seek_none.mp e)⟩
    | some p =>
      have nz := seek_some e
      have kt := ih.2.resolve_right (fun z => nz (by rw [z]; rfl))
      exact ⟨ih.1.advance nz, Or.inl (congrArg Nat.succ kt)⟩

theorem solve_correct (d : ℕ) (M : Matrix m n F) :
    Good M (solve d M) ∧ residual M (solve d M).G = 0 := by
  have h := progress M d (Fintype.card n)
  exact ⟨h.1, h.2.elim (fun full => h.1.exhausted full.ge) id⟩

theorem solve_rank (d : ℕ) (M : Matrix m n F) : (solve d M).k = M.rank :=
  (solve_correct d M).1.rank_eq (solve_correct d M).2

theorem solve_inner (d : ℕ) (M : Matrix m n F) :
    M * (solve d M).G * M = M :=
  (sub_eq_zero.mp (solve_correct d M).2).symm

theorem solve_inv (d : ℕ) {A : Matrix n n F} (h : A.det ≠ 0) :
    (solve d A).G = A⁻¹ := by
  have hu := isUnit_iff_ne_zero.mpr h
  have hi : A * (solve d A).G = 1 := by
    calc
      _ = A * (solve d A).G * A * A⁻¹ := (Matrix.mul_nonsing_inv_cancel_right A _ hu).symm
      _ = _ := by rw [solve_inner, Matrix.mul_nonsing_inv A hu]
  exact (Matrix.inv_eq_right_inv hi).symm

theorem solve_factor {M : Matrix m n F} (h : M.rank ≤ d) :
    (solve d M).U * (solve d M).V = M := by
  rw [(solve_correct d M).1.factors (by rwa [solve_rank]), solve_inner]

end BoundedRank.LA
