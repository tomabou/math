import FastLDMI.Execution.Control.Power
import FastLDMI.Numeric.Dynamic.MarginCode

/-! The look-ahead test compares two scalar counts, after multiplying the first by a fixed-degree power of the ratio. -/

namespace FastLDMI.Steps.Arithmetic
open Numeric Numeric.Machine Numeric.Dynamic Evaluation
variable {A B C : Type} {m n b a i j t u v D N R L M Q : ℕ}

open Numeric.Dynamic.Margin

theorem first_safe {s : ℕ} (h : 8*s ≤ b) (e : 8 ≤ b) :
    Safe b firstCode s :=
  (Safe.low e).times Safe.copy e (show s ≤ b by omega) h

theorem step_safe {s : ℕ} (hr : R ≤ b) (hs : s ≤ b) (h : R*s ≤ b) :
    Safe b stepCode (R,s) :=
  Safe.left.times Safe.right hr hs h

theorem test_safe {p q : ℕ} (h : 0 < n) (hr : 0 < R) (d : 0 < D)
    (hp : p ≤ n) (hq : q ≤ n) :
    Safe (R^D*n) (testCode D) (R,p,q) := by
  let b := R^D*n
  have rb : R^D ≤ b := Nat.le_mul_of_pos_right _ h
  have nb : n ≤ b := Nat.le_mul_of_pos_left _ (Nat.pow_pos hr)
  have r := (Nat.le_self_pow d.ne' R).trans rb
  have a : 1 ≤ b := h.trans_le nb
  let z := (R,p,q)
  have y := (Safe.copy (b:=b) (x:=z)).snd.fst
  have one := Safe.low (x:=z) (h:=by decide) a
  have v := Safe.branch (one.le y a (hp.trans nb)) (fun _ => y) (fun _ => one)
  have e : (if 1 ≤ p then p else 1) ≤ n := by split <;> omega
  have w := power_safe (Safe.left (z:=z)) hr le_rfl r rb
  apply Safe.cast
  exact (w.times v rb (e.trans nb) (Nat.mul_le_mul_left _ e)).lt Safe.right.snd
    (Nat.mul_le_mul_left _ e) (hq.trans nb)

end FastLDMI.Steps.Arithmetic
