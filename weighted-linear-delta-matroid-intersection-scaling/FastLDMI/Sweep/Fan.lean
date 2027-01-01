import FastLDMI.Sweep.Ordered
import FastLDMI.Frontier.Rank

/-!
# Hub-row semantics of the computed schedule

A column basis change e_j ↦ e_j − ρ(j)e_h is a single fork.
Alternation cancels its quadratic term over arbitrary fields.
-/

namespace FastLDMI.Sweep

open MM MM.Schur Matrix Finset TimeSplit
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n k p m r H N u M : ℕ} {d : Bank} {ε C : ℝ}
open Polar.Frontier LDMI

variable {S : Scheme K k n} {q : Fin k → Fin n} {A : Sq K n} {Y : Rect K k n}

def current (A : Sq K n) (S : Scheme K k n) (Y : Rect K k n) (t : ℕ) : Sq K n :=
  Matrix.of fun i j => A i j + ∑ a, if a.val < t then term S Y a i j else 0

theorem current_start (A : Sq K n) (S : Scheme K k n) (Y : Rect K k n) :
    current A S Y 0 = A := by
  ext i j
  simp [current]

theorem current_step (A : Sq K n) (S : Scheme K k n) (Y : Rect K k n)
    (t : Fin k) (i j : Fin n) :
    current A S Y (t.val+1) i j = current A S Y t.val i j + term S Y t i j := by
  have e (a : Fin k) : (if a.val < t.val+1 then term S Y a i j else 0) =
      (if a.val < t.val then term S Y a i j else 0) +
      (if a = t then term S Y t i j else 0) := by
    by_cases h : a = t
    · subst a; simp
    · simp only [if_neg h,add_zero,show a.val < t.val+1 ↔ a.val < t.val by omega]
  simp only [current,Matrix.of_apply,e,sum_add_distrib,add_assoc]
  simp

theorem current_last (A : Sq K n) (S : Scheme K k n) (Y : Rect K k n) :
    current A S Y k = A + crossed S Y id := by
  ext i j
  simp only [current,Matrix.of_apply,Matrix.add_apply,crossed_cell,Fin.isLt,if_true,term,id]

theorem Serial.hub (e : Serial S q (selected A q) Y) (t : Fin k) (j : Fin n) :
    Y t j = current A S Y t.val (q t) j := e t j

theorem Serial.next (e : Serial S q (selected A q) Y) (t : Fin k) :
    current A S Y (t.val+1) =
      adjust (q t) (S.rho t) (current A S Y t.val) := by
  ext i j
  rw [current_step,adjust_cell,term,e.hub,e.hub]; ring

theorem Serial.alt (e : Serial S q (selected A q) Y) (a : Alt A)
    (t : ℕ) (h : t ≤ k) : Alt (current A S Y t) := by
  induction t with
  | zero => rwa [current_start]
  | succ t ih =>
    have u := e.next ⟨t,h⟩
    rw [show current A S Y (t+1) = _ from u]
    exact adjust_alt _ _ (ih (by omega))

def move (S : Scheme K k n) (q : Fin k → Fin n) (t : Fin k) :=
  fork (q t) (-(S.rho t))

/-- The schedule executes the exact congruence at every intermediate step. -/
theorem Serial.congruence (e : Serial S q (selected A q) Y) (a : Alt A)
    (f : ∀ t, S.rho t (q t) = 0) (t : Fin k) :
    current A S Y (t.val+1) =
      (move S q t)ᵀ * current A S Y t.val * move S q t := by
  rw [e.next,adjust_eq (f t) (e.alt a _ t.isLt.le),fork_inverse (f t)]
  rfl

end
end FastLDMI.Sweep
