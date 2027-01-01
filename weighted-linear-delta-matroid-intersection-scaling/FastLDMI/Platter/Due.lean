import FastLDMI.Platter.Slack
import FastLDMI.Platter.Repair

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Platter
open Global Global.Finder Polar Bundle Arms Arbor Scaling Small
noncomputable section
set_option synthInstance.maxSize 1800
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P : Input V K} {L : Matrix V V K} {x : Bed V K}
    {m : V → V} {h i j : V} {H : Finset V}
    {N M R γ b c t n f : ℕ} {ε : ℝ}
open Numeric.Dispatch Global.Finder.Plate LDMI.Check
variable {w g a₀ : ℕ} {useTies : Bool}

theorem narrow.due (s : narrow useTies N g b) (p : 0 < b) (u : b+1 ≤ N)
    (y : g ≤ w^2) (c f : ℕ) :
    Tied.due N f c b ≤ 1154*f * discount N c * N * b * w := by
  have e := s.eligible p (by omega) y
  have m := side (root_sq e.pos) e
  have a : b+1 ≤ 2*b := by omega
  have l : (b+1)*N ≤ 2 * discount N c * N * b * w := by
    calc
      _ ≤ (2*b)*N := Nat.mul_le_mul_right _ a
      _ ≤ (2*b)*N*discount N c*w :=
        (Nat.le_mul_of_pos_right _ (discount_pos N c)).trans (Nat.le_mul_of_pos_right _ e.width)
      _ = _ := by ring
  have t : (b+1)^2*root (b+1)*(eighth (b+1)+c) ≤ 1152*discount N c*N*b*w := by
    rw [mul_assoc]
    calc
      _ ≤ (2*b)^2 * (144*root N*discount N c) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left a _) (s.term p u c)
      _ = 576*b*discount N c*(root N*b) := by ring
      _ ≤ 576*b*discount N c*(2*N*w) := Nat.mul_le_mul_left _ m
      _ = _ := by ring
  exact (Nat.mul_le_mul_left f (Nat.add_le_add l t)).trans_eq (by ring)

open Pulse

def times (a b : ℕ) := do
  let x ← ref a
  let y ← ref b
  ref (x*y)

def qualify (u : Bool) (N g b : ℕ) := do
  let x ← times 4 N
  let h ← invoke (MM.Bank.repeated x 7)
  let w ← invoke (MM.Bank.repeated g 40)
  let r ← lt h w
  let y ← times b b
  let m ← times N g
  let i ← Pulse.le y m
  let s ← times y g
  let n ← times N N
  let j ← Pulse.le s n
  let t ← Pulse.both i j
  let a ← Pulse.both r t
  Pulse.both u a

theorem qualify_val (u : Bool) (N g b : ℕ) : (qualify u N g b).val ↔ narrow u N g b := by
  simp only [qualify,narrow,times,bind_val,ref_val,invoke_val,MM.Bank.repeated_eq,both_val,lt,
    Pulse.le,decide_eq_true_eq,sq]

theorem qualify_time (u : Bool) (N g b : ℕ) : (qualify u N g b).time ≤ 400 := by
  simp only [qualify,times,bind_time,ref_time,invoke_time,MM.Bank.repeated_eq,Pulse.both,lt,
    Pulse.le,test_time,ite_self]
  decide

end
end FastLDMI.Platter
