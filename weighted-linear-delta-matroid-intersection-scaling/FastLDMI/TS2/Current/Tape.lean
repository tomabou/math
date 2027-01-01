import FastLDMI.TS2.Current.Thin

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Current

open Pulse (ref read fmul fsub tab tab_val tab_le bind_val bind_time ref_val ref_time
  test test_val test_time equal)
open Unroll
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {v : Axis V} {P : Input V K} {r f : V → K} {k : ℕ}
    {x y : Stripe V K} {D : Finset V} {s : Fin k → Event V K}
    {o : Event V K} {L M : Matrix V V K} {h : V}

def sweep (v : Axis V) (s : Fin k → Event V K) (r : V → K) :=
  Pulse.steps r (touch v s) k le_rfl

theorem sweep_val (p : Unroll.Path P D s) (v : Axis V) (f : V → K) :
    (sweep v s (Gauge.pull (p.L 0) f)).val = Gauge.pull (p.L k) f := by
  apply Pulse.steps_induction _ _ (fun j g => g = Gauge.pull (p.L j) f) rfl
  intro i g h
  rw [h,touch_val p,(p.step i).matrix,Gauge.pull,Gauge.pull,Gauge.pull,
    Matrix.mul_inv_rev,vecMul_vecMul]

theorem sweep_time (v : Axis V) (s : Fin k → Event V K) (r : V → K)
    (h : k ≤ v.len) : (sweep v s r).time ≤ 32*(v.len+1)^2 := by
  refine (Pulse.steps_le r (touch_time v s) le_rfl).trans ?_
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _).trans
    (by nlinarith [Nat.zero_le v.len,Nat.zero_le (v.len^2)])

theorem same (p : Unroll.Valid P D x L) (w : Bottom x)
    (i : V) (n : P.mate i ≠ i) : x.q i + x.q (P.mate i) = P.pay i + P.pay (P.mate i) := by
  have u := p.real i
  cases e : x.nodes (x.m i) with
  | fork => exact (w i _ _ _ _ e).elim
  | point =>
    rw [e] at u
    cases u with
    | point r => exact (n (by
        have h := (r.singleton i).mp rfl
        rw [h,r.fixed])).elim
  | pair =>
    rw [e] at u
    cases u with
    | pair r =>
      rcases (r.two i).mp rfl with a|a
      · rw [a];exact r.amount
      rw [a,r.returnTo,add_comm,add_comm (P.pay _)]
      exact r.amount

end Current

end
end FastLDMI.TS2
