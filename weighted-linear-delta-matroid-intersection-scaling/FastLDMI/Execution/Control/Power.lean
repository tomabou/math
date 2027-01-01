import FastLDMI.Execution.Control.Primitives
import FastLDMI.Numeric.Dynamic.Numbers

/-! Every multiplication in a fixed-degree power is bounded by a power of a positive upper bound on the base. Literals are generated one increment at a time. -/

namespace FastLDMI.Steps.Arithmetic
open Numeric Numeric.Machine Numeric.Dynamic Evaluation
variable {A B C : Type} {m n b a i j t u v D N R L M Q : ℕ}

open Numeric.Dynamic.Margin

theorem power_safe {f : A → ℕ} {p : Prog f} {x : A} (u : Safe b p x)
    (pos : 0 < N) (r : f x ≤ N) (a : N ≤ b) (s : N^D ≤ b) :
    Safe b (power p D) x := by
  induction D with
  | zero =>
    rw [power]
    apply Safe.cast
    exact Safe.low (by omega)
  | succ d ih =>
    rw [power]
    apply Safe.cast
    have e : N^d ≤ b := (Nat.pow_le_pow_right pos (Nat.le_succ d)).trans s
    refine Safe.times (ih e) u ((Nat.pow_le_pow_left r _).trans e) (r.trans a) ?_
    rw [← pow_succ]
    exact (Nat.pow_le_pow_left r _).trans s

theorem literal_safe {x : A} (h : a ≤ b) : Safe b (literal A a) x := by
  induction a with
  | zero => exact Safe.low (Nat.zero_le _)
  | succ d ih =>
    rw [literal]
    exact (ih (by omega)).plus (Safe.low (by omega)) h

end FastLDMI.Steps.Arithmetic
