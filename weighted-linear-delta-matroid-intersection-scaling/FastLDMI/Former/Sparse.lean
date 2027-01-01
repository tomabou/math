import FastLDMI.Former.Substitute

/-! # Complete forward substitution with the incidence bound -/
open Matrix Finset LDMI
namespace FastLDMI.Former
open Polar Arbor Unroll Replay Response MM MM.Schur Pulse Redo
noncomputable section
variable {V K : Type} [DecidableEq V] [Field K] [DecidableEq K] {k n H : ℕ}
  {s : Fin k → Event V K} {a : Fin k → List V} {P : Input V K} {D : Finset V}
  {e : V ≃ Fin n}

def next (v : Axis V) (a : Fin k → List V) (T : Sq K k) (X : Matrix (Fin k) V K)
    (i : Fin k) (z : Board V K k) := do
  let y ← tab v (cell X i)
  let u ← steps y (accumulate a T z i) k le_rfl
  put z i u

def sparse (v : Axis V) (s : Fin k → Event V K) (T : Sq K k) (X : Matrix (Fin k) V K) := do
  let a ← catalog v s
  let z ← tab (slots k) (read X)
  let y ← steps z (next v a T X) k le_rfl
  ref (Matrix.of y)

variable [Fintype V] (w : Path P D s)
include w

theorem board (v : Axis V) (d : Catalog s a) (z : Board V K k) :
    (steps z (next v a (earlier s) (rho s * w.L 0)) k le_rfl).val = delta w := by
  let R (t : ℕ) (z : Board V K k) := ∀ j : Fin k, j.val < t → z j = delta w j
  have b : R 0 z := fun _ h => (Nat.not_lt_zero _ h).elim
  have u (i : Fin k) (y : Board V K k) (h : R i y) :
      R (i.val+1) (next v a (earlier s) (rho s * w.L 0) i y).val := by
    have l := substituted w d (z:=y) (i:=i) h
    intro j p
    simp only [next,bind_val,tab_val,cell_val,l,Pulse.put]
    by_cases m : j = i
    · subst j; rw [Function.update_self]
    exact (Function.update_of_ne m ..).trans (h _ (by omega))
  exact funext fun i => steps_induction _ _ R b u le_rfl i i.isLt

theorem sparse_val (v : Axis V) :
    (sparse v s (earlier s) (rho s * w.L 0)).val = delta w := by
  rw [sparse,bind_val,bind_val,bind_val,board w v (catalog_val v s)]
  rfl

def expense (s : Fin k → Event V K) (n : ℕ) (i : Fin k) :=
  13+11*n+33*k + 27*∑ j, amount s i j

theorem next_time (v : Axis V) (d : Catalog s a) (X : Matrix (Fin k) V K)
    (i : Fin k) (z : Board V K k) :
    (next v a (earlier s) X i z).time ≤ expense s v.len i := by
  have l := tab_le v (p:=cell X i) (n:=7) (fun j => le_rfl)
  have t := variable_all (tab v (cell X i)).val (accumulate a (earlier s) z i)
    _ (accumulate_time w d z i)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    ← Finset.mul_sum] at t
  simp only [next,bind_time,Pulse.put,expense]
  linarith

def sparseFee (n H : ℕ) := 90*(n+1)^2 + 27*n*H^2

theorem sparse_time (v : Axis V) (h : (limits e s).Bounded H) (b : k ≤ n)
    (X : Matrix (Fin k) V K) :
    (sparse v s (earlier s) X).time ≤ sparseFee n H := by
  have c := catalog_time v s
  have a := catalog_val v s
  have r := tab_le (slots k) (p:=read X) (n:=3) (fun i => le_rfl)
  have l := variable_all (tab (slots k) (read X)).val (next v (catalog v s).val (earlier s) X)
    _ (next_time w v a X)
  simp only [expense,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    ← Finset.mul_sum,size v e,slots_len] at l c r
  simp only [sparse,bind_time,ref_time,sparseFee]
  nlinarith [volume h,Nat.mul_le_mul_right n b,Nat.mul_le_mul b b]

end
end FastLDMI.Former
