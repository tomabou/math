import GMP.Charge.Transport
import GMP.Charge.Start

/-!
# Day-to-day bookkeeping for the corrected service
-/

namespace GMP.Charge

open GMP.Panels GMP.Queries GMP.Structures
open GMP.Panels.FrozenChart (batchWidth)
open GMP.Records.Estimate (budget)
open GMP.Records.Middle (threes)
open GMP.Search GMP.Search.Ordered.Input

variable {W E Y : Type} {n m k cap j c r b u p g f d d₀ a₀ : ℕ}
  {F : Thick.Device W E} {sys : Posts.System Tracks.Badge Y}
  {rate : ℕ → ℕ} {K : ℝ}

theorem prepaid {press setup prep total : ℕ}
    (first : press ≤ b*(m*Time.width n)) (fixed : setup ≤ F.cost n*m)
    (zero : prep ≤ F.cost n) (charged : total ≤ press + setup + prep + 1000) :
    total ≤ start F n m b := by
  unfold start
  omega

theorem pay_final {old after fees next before saved send work prep total : ℕ}
    (price : send ≤ fees + ship n k cap c)
    (flow : work + next ≤ Press.width k cap true * Tracks.cost (Time.width n) + before)
    (refresh_cost : prep ≤ refresh F n k cap)
    (charged : total ≤ send + work + prep + 998)
    (credit : old = saved + (k+1)*fees + before) (balance : after = saved + next) :
    total + Press.balance k fees old after (k+1) ≤
      feeAt F n k cap c k + Press.balance k fees old after k := by
  rw [Press.pay_end,Press.balance,ite_eq_left le_rfl,feeAt,ite_eq_right (lt_irrefl k),change]
  rw [Nat.succ_mul] at credit
  omega

theorem pay_step {old after fees next before saved i send work prep total : ℕ}
    (index : i < k+1) (last : ¬ i+1 < k+1)
    (price : send ≤ fees + ship n k cap c)
    (flow : work + next ≤ Press.width k cap true * Tracks.cost (Time.width n) + before)
    (refresh_cost : prep ≤ refresh F n k cap)
    (charged : total ≤ send + work + prep + 998)
    (credit : old = saved + (k+1)*fees + before) (balance : after = saved + next) :
    total + Press.balance k fees old after (i+1) ≤
      feeAt F n k cap c i + Press.balance k fees old after i := by
  obtain rfl : i = k := by omega
  exact pay_final price flow refresh_cost charged credit balance

end GMP.Charge
