import FastLDMI.Blocking.Pipe.Burst

/-! The local gas can cross the cutoff by at most one tick's two marks. A soft stop exhausts the supplied input. -/

namespace FastLDMI.Blocking.Route.Pipe.Spool
open Finset

variable {I A O S Y : Type} [DecidableEq I]
    {L cap u v w n m : ℕ} {C D E : Finset I}

variable {s t r : S} {a b d : Bill I} {x : A} {y : O}
    {xs us vs : List A} {ys zs : List O} {win : Bool}

variable {f : A → S} {p : Driver I A O S} {e : Pulse I O}
    {hard : Bool}

@[simp] theorem Bill.stock_tick (C : Finset I) : Bill.tick.stock C = C := by simp [stock,tick]

theorem Burst.range (h : Burst p L n C s xs t us ys hard a) :
    (hard = true → n ≤ a.gas L C) ∧ a.gas L C ≤ n+2*L := by
  induction h with
  | stop => simp
  | idle => simp
  | take _ _ ih =>
    rw [Bill.gas_join,Bill.gas_tick,Bill.stock_tick]
    constructor
    · intro e;have := ih.1 e;omega
    omega
  | @give C s r e xs t us ys n hard a _ q ih =>
    rw [Bill.gas_join]
    constructor
    · intro k
      have := ih.1 k
      omega
    by_cases k : n+1 ≤ e.bill.gas L C
    · rw [Nat.sub_eq_zero_of_le k] at q
      cases q
      rw [Bill.gas_empty,Nat.add_zero]
      have b := (e.price L C).2
      rw [Nat.mul_comm L] at b
      omega
    omega

theorem Burst.quiet (h : Burst p L n C s xs t us ys false a) :
    us = [] ∧ ∃ f, p t = .need f := by
  generalize e : false = hard at h
  induction h with
  | stop => contradiction
  | idle h => exact ⟨rfl,_,h⟩
  | take _ _ ih | give _ _ ih => exact ih e

theorem Burst.advance (h : Burst p L n C s xs t us ys true a) (m : 0 < n) :
    0 < a.ticks := by
  cases h with
  | stop => contradiction
  | give | take => simp [Bill.tick,Bill.join,Pulse.bill]

end FastLDMI.Blocking.Route.Pipe.Spool
