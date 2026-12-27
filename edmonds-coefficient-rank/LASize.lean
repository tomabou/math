import LASolve
import ModelMatrix

/-!
# Height of the elimination state

After a successful pivot the updated matrix is an embedded minor inverse.
This permits a fresh estimate from the original input at each pass. Merely
applying the height estimates for field operations to the recursively
updated matrix would give a far larger bound.
-/

set_option autoImplicit false
noncomputable section
namespace BoundedRank.LA
open Matrix

variable {m n F : Type} [Field F] [Height F] [Fintype m] [Fintype n]
  [DecidableEq m] [DecidableEq n] {d H : ℕ}
  {M : Matrix m n F} {s : State m n F d}

def mgHeight (n H : ℕ) := n * (H + invHeight n H + 1)
def gmHeight (m n H : ℕ) := m * (invHeight n H + H + 1)
def residualHeight (m n H : ℕ) := H + m * (mgHeight n H + H + 1) + 1
def factorHeight (m n H : ℕ) := residualHeight m n H + residualHeight m n H

theorem Good.ht_G (hs : Good M s) (h : ∀ a b, ht (M a b) ≤ H) (b : n) (a : m) :
    ht (s.G b a) ≤ invHeight (Fintype.card n) H := by
  obtain ⟨I,J,sel⟩ := hs.sel
  by_cases ha : a ∈ Set.range I
  · by_cases hb : b ∈ Set.range J
    · obtain ⟨i,rfl⟩ := ha
      obtain ⟨j,rfl⟩ := hb
      change ht ((s.G.submatrix J I) j i) ≤ _
      rw [sel.minor_inverse]
      apply (ht_invMatrix (A := M.submatrix I J) (fun r c => h (I r) (J c)) j i).trans
      rw [Fintype.card_fin]
      exact invHeight_mono hs.cap le_rfl
    · simp [sel.supportCol _ _ hb]
  · simp [sel.supportRow _ _ ha]

theorem Good.ht_MG (hs : Good M s) (h : ∀ a b, ht (M a b) ≤ H) (a i : m) :
    ht ((M * s.G) a i) ≤ mgHeight (Fintype.card n) H :=
  ht_mulM h (hs.ht_G h) a i

theorem Good.ht_GM (hs : Good M s) (h : ∀ a b, ht (M a b) ≤ H) (j b : n) :
    ht ((s.G * M) j b) ≤ gmHeight (Fintype.card m) (Fintype.card n) H :=
  ht_mulM (hs.ht_G h) h j b

theorem Good.ht_R (hs : Good M s) (h : ∀ a b, ht (M a b) ≤ H) (i : m) (j : n) :
    ht (residual M s.G i j) ≤ residualHeight (Fintype.card m) (Fintype.card n) H := by
  rw [residual, Matrix.sub_apply]
  exact (ht_sub _ _).trans (Nat.succ_le_succ (Nat.add_le_add (h i j)
    (ht_mulM (hs.ht_MG h) h i j)))

variable [Index m] [Index n]

private theorem factors_bounded (d t : ℕ) (h : ∀ a b, ht (M a b) ≤ H) :
    let s := (turn M)^[t] (initial m n F d)
    (∀ a q, ht (s.U a q) ≤ factorHeight (Fintype.card m) (Fintype.card n) H) ∧
    (∀ q b, ht (s.V q b) ≤ factorHeight (Fintype.card m) (Fintype.card n) H) := by
  induction t with
  | zero =>
    constructor <;> intro a b <;> change ht (0 : F) ≤ _ <;> simp
  | succ t ih =>
    let s := (turn M)^[t] (initial m n F d)
    have good : Good M s := (progress M d t).1
    have hr := good.ht_R h
    rw [Function.iterate_succ_apply']
    change (∀ a q, ht ((turn M s).U a q) ≤ factorHeight (Fintype.card m) (Fintype.card n) H) ∧
      (∀ q b, ht ((turn M s).V q b) ≤ factorHeight (Fintype.card m) (Fintype.card n) H)
    unfold turn
    cases e : seek (residual M s.G) with
    | none => exact ih
    | some p =>
      constructor
      · intro a q
        change ht (if q.val = s.k then residual M s.G a p.2 else s.U a q) ≤ _
        split
        · exact (hr a p.2).trans (Nat.le_add_right _ _)
        · exact ih.1 a q
      · intro q b
        change ht (if q.val = s.k then (residual M s.G p.1 p.2)⁻¹ *
          residual M s.G p.1 b else s.V q b) ≤ _
        split
        · exact (ht_mul _ _).trans (Nat.add_le_add ((ht_inv _).trans (hr _ _)) (hr _ _))
        · exact ih.2 q b

theorem ht_solveG (d : ℕ) (h : ∀ a b, ht (M a b) ≤ H) (j : n) (i : m) :
    ht ((solve d M).G j i) ≤ invHeight (Fintype.card n) H :=
  (solve_correct d M).1.ht_G h j i

theorem ht_solveU (d : ℕ) (h : ∀ a b, ht (M a b) ≤ H) (i : m) (q : Fin d) :
    ht ((solve d M).U i q) ≤ factorHeight (Fintype.card m) (Fintype.card n) H :=
  (factors_bounded d (Fintype.card n) h).1 i q

theorem ht_solveV (d : ℕ) (h : ∀ a b, ht (M a b) ≤ H) (q : Fin d) (j : n) :
    ht ((solve d M).V q j) ≤ factorHeight (Fintype.card m) (Fintype.card n) H :=
  (factors_bounded d (Fintype.card n) h).2 q j

end BoundedRank.LA
