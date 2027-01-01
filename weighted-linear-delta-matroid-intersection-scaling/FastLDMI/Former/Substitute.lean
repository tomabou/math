import FastLDMI.Former.Scatter

/-! # A single row of sparse forward substitution -/
open Matrix Finset LDMI
namespace FastLDMI.Former
open Polar Arbor Unroll Replay Response MM MM.Schur Pulse Redo
noncomputable section
variable {V K : Type} [DecidableEq V] [Field K] {k n H : ℕ}
  {s : Fin k → Event V K} {a : Fin k → List V} {P : Input V K} {D : Finset V}

theorem sum_succ (f : Fin k → K) (t : Fin k) :
    (∑ j, if j.val < t.val+1 then f j else 0) =
    (∑ j, if j.val < t.val then f j else 0) + f t := by
  have e (i : Fin k) : (if i.val < t.val+1 then f i else 0) =
      (if i.val < t.val then f i else 0)+(if i = t then f t else 0) := by
    by_cases y : i = t
    · subst i; simp
    · simp only [if_neg y,add_zero,show i.val < t.val+1 ↔ i.val < t.val by omega]
  simp only [e,sum_add_distrib]; simp

abbrev Board (V K : Type) (k : ℕ) := Fin k → V → K
variable [DecidableEq K]

def accumulate (a : Fin k → List V) (T : Sq K k) (z : Board V K k)
    (i j : Fin k) (y : V → K) := do
  let c ← cell T i j
  let b ← fzero c
  test b (fun _ => ref y) fun _ => do
    let l ← read a j
    let x ← read z j
    addRow l c x y

variable [Fintype V] (w : Path P D s) (d : Catalog s a)
include w d

theorem accumulate_time (z : Board V K k) (i j : Fin k) (y : V → K) :
    (accumulate a (earlier s) z i j y).time ≤ 24 + 27*amount s i j := by
  simp only [accumulate,bind_time,cell_val,cell_time,fzero,test_time,ref_time,
    decide_eq_true_eq,Pulse.read]
  split
  · omega
  next h =>
    have e := (earlier_support w i j h).2
    have t := addRow_time (a j) (earlier s i j) (z j) y
    rw [d.length] at t
    rw [amount,if_pos e]
    omega

theorem accumulate_val {z : Board V K k} {i : Fin k} (h : ∀ j, j < i → z j = delta w j)
    (j : Fin k) (y : V → K) (x : V) :
    (accumulate a (earlier s) z i j y).val x = y x + earlier s i j * delta w j x := by
  simp only [accumulate,bind_val,cell_val,fzero,test_val,ref_val,decide_eq_true_eq,Pulse.read]
  split
  next p => rw [p,zero_mul,add_zero]
  next p =>
    rw [h _ (earlier_support w i j p).1]
    exact addRow_get w d _ _ _ _

theorem substituted {z : Board V K k} {i : Fin k} (h : ∀ j, j < i → z j = delta w j) :
    (steps ((rho s * w.L 0) i) (accumulate a (earlier s) z i) k le_rfl).val =
      delta w i := by
  let R (t : ℕ) (y : V → K) := ∀ x, y x = (rho s * w.L 0) i x +
    ∑ j : Fin k, if j.val < t then earlier s i j * delta w j x else 0
  have b : R 0 ((rho s * w.L 0) i) := by intro x; simp
  have u (j : Fin k) (y : V → K) (r : R j y) :
      R (j.val+1) (accumulate a (earlier s) z i j y).val := by
    intro x
    rw [accumulate_val w d h,r x,sum_succ (fun j => earlier s i j * delta w j x),add_assoc]
  ext x
  have l := steps_induction _ _ R b u le_rfl x
  simpa only [Fin.isLt,if_true,← row_rule] using l

end
end FastLDMI.Former
