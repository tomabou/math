import FastLDMI.TS2.Rates.Digits

/-! # Counting doublings with only the comparison of the current power -/
namespace FastLDMI.Audit.Queue
open TS2 TS2.Clock
noncomputable section

open Scaling TS2.Rates.Scalar

def double (N c w : ℕ) (next : Unit → Pulse ℕ) := do
  let more ← Pulse.le w N
  Pulse.test more (fun _ => do
    let _ ← Pulse.plus w w
    let _ ← Pulse.minus c 1
    let t ← next ()
    Pulse.plus t 1) (fun _ => Pulse.ref 0)

/-- The unused depth guard is absent. The recursive premise is indexed by
the results of the two scalar instructions on the taken branch. -/
inductive Counter (N : ℕ) : ℕ → ℕ → Pulse ℕ → Prop where
  | stop {w c} : N < w → Counter N c w (double N c w (fun _ => Pulse.ref 0))
  | more {w c p} : w ≤ N →
      Counter N (Pulse.minus c 1).val (Pulse.plus w w).val p →
      Counter N c w (double N c w (fun _ => p))

variable {N c w k : ℕ} {p q : Pulse ℕ}

theorem Counter.deterministic (a : Counter N c w p) (b : Counter N c w q) : p = q := by
  induction a generalizing q with
  | stop u => cases b with
    | stop => rfl
    | more v => exact (u.not_ge v).elim
  | more u _ ih => cases b with
    | stop v => exact (v.not_ge u).elim
    | more _ t => rw [ih t]

theorem doubled (N c w : ℕ) :
    double N (c+1) w (fun _ => count N c (w+w)) = count N (c+1) w := by
  rw [count]
  rfl

theorem counter_exact (p : 0 < N) (a : k ≤ bits N) (e : bits N < c+k) :
    Counter N c (2^k) (count N c (2^k)) := by
  induction c generalizing k with
  | zero => omega
  | succ c ih =>
    rw [← doubled]
    by_cases h : 2^k ≤ N
    · apply Counter.more h
      have g := (bits_test p k).mp h
      have b := ih (k:=k+1) (by omega) (by omega)
      rw [pow_succ,mul_two] at b
      exact b
    · have f : double N (c+1) (2^k) (fun _ => count N c (2^k+2^k)) =
          double N (c+1) (2^k) (fun _ => Pulse.ref 0) := by
        simp [double,Pulse.le,Pulse.test,Pulse.link,Bind.bind,h]
      rw [f]
      exact .stop (Nat.lt_of_not_ge h)

theorem from_input (p : 0 < N) : Counter N (N+N) 1 (count N (N+N) 1) := by
  have h : bits N ≤ N :=
    Nat.le_of_not_gt (mt (bits_test p N).mpr Nat.lt_two_pow_self.not_ge)
  simpa only [pow_zero] using counter_exact (k:=0) (c:=N+N) p (Nat.zero_le _) (by omega)

end
end FastLDMI.Audit.Queue
