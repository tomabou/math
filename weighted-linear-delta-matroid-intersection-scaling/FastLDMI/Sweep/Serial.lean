import FastLDMI.Sweep.Halves

/-!
# Strictly earlier update semantics

Each supplied row is the current matrix row just before the
corresponding basis change. The right subproblem is initialized
from all completed left rows.
-/

namespace FastLDMI.Sweep

open MM MM.Schur Matrix Finset TimeSplit
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n k p m r H N u M : ℕ} {d : Bank} {ε C : ℝ}

def term (S : Scheme K k n) (Y : Rect K k n) (a : Fin k) (i j : Fin n) :=
  Y a i * S.rho a j - S.rho a i * Y a j

def Serial (S : Scheme K k n) (q : Fin k → Fin n) (X Y : Rect K k n) :=
  ∀ i j, Y i j = X i j + ∑ a, if a < i then term S Y a (q i) j else 0

def stack (L : Rect K (early k) n) (R : Rect K (late k) n) : Rect K k n :=
  Matrix.of (merge L R)

variable {S : Scheme K k n} {q : Fin k → Fin n} {X : Rect K k n}
    {L : Rect K (early k) n} {R : Rect K (late k) n}

theorem term_before (S : Scheme K k n) (i : Fin (early k)) (a b : Fin n) :
    term S (stack L R) (before k i) a b = term (S.restrict (before k)) L i a b := by
  simp [term,stack,merge_before,Scheme.restrict]

theorem term_after (S : Scheme K k n) (i : Fin (late k)) (a b : Fin n) :
    term S (stack L R) (after k i) a b = term (S.restrict (after k)) R i a b := by
  simp [term,stack,merge_after,Scheme.restrict]

theorem Serial.base (S : Scheme K k n) (q : Fin k → Fin n) (X : Rect K k n)
    (h : k ≤ 1) : Serial S q X X := by
  intro i j
  have w (a : Fin k) : ¬a < i := by omega
  simp [w]

theorem Serial.combine
    (a : Serial (S.restrict (before k)) (q ∘ before k) (draw X (before k)) L)
    (b : Serial (S.restrict (after k)) (q ∘ after k)
      (draw X (after k) + crossed (S.restrict (before k)) L (q ∘ after k)) R) :
    Serial S q X (stack L R) := by
  intro i j
  obtain ⟨i,rfl⟩|⟨i,rfl⟩ := halves i
  · rw [split_sum]
    have rev (t : Fin (late k)) : ¬ after k t < before k i := (ordered i t).not_gt
    simp only [stack,Matrix.of_apply,merge_before]
    simp only [before_lt,rev,if_false,sum_const_zero,add_zero]
    have w := a i j
    rw [w]
    congr 1
    apply sum_congr rfl
    intro t _
    rw [← term_before (R:=R)]
    rfl
  · rw [split_sum]
    simp only [stack,Matrix.of_apply,merge_after]
    simp only [after_lt,ordered,if_true]
    have w := b i j
    rw [Matrix.add_apply,crossed_cell,add_assoc] at w
    rw [w]
    congr 1
    congr 1
    · apply sum_congr rfl
      intro t _
      exact (term_before (L:=L) (R:=R) S t (q (after k i)) j).symm
    · apply sum_congr rfl
      intro t _
      rw [← term_after (L:=L)]
      rfl

end
end FastLDMI.Sweep
