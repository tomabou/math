import Rank2.Large.Colour
import Rank2.Large.Powers

/-! A scale q with 2m ≤ 2q^400. The blocking threshold is q^56, the
number of later phases q^112, and a cache holds q^172 pivot factors.
The full search may call the colouring routine O(q²) times per round. -/
set_option autoImplicit false
set_option exponentiation.threshold 2000
namespace Rank2.Large.Paint
open Cache
variable {q t n i e : ℕ}

theorem path_bound (hq : 1 ≤ q) :
    Mono q (pathCost (q^172) (q^403) (q^403)) 144 575 := by
  have c := Mono.const q
  have N := Mono.power q 403
  have hr : Mono q (readCost (q^172)) 16 172 :=
    ((Mono.power q 172).scale 10).sum (c 6) hq
  have hv : Mono q (visitCost (q^403) (readCost (q^172))) 58 575 :=
    (N.mul (hr.sum (c 40) hq)).sum (c 2) hq
  have ht : Mono q (turnCost (q^172) (q^403)) 83 575 :=
    (N.mul ((hr.scale 3).sum (c 25) hq)).sum (c 10) hq
  exact (hv.add ht).sum (c 3) hq

theorem digits_bound (hq : 1 ≤ q) :
    Mono q (Flow.digits (q^403)) 3 172 := by
  apply Nat.log_lt_of_lt_pow (by positivity)
  rw [Nat.mul_comm 3,pow_mul]
  have h : q^403 ≤ (q^172)^3 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hq (by decide)
  exact h.trans_lt (Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide))

theorem cycle_bound (hq : 1 ≤ q) :
    Mono q (cycleCost (q^172) (q^403) (1+q^56+q^112)) 536 978 := by
  have N := Mono.power q 403
  have c := Mono.const q
  have hr : Mono q (rootCost (q^403)) 46 575 :=
    ((N.scale 24).sum (c 10) hq).sum (N.mul (((digits_bound hq).times 3).sum (c 3) hq)) hq
  have hd := (((c 1).sum (Mono.power q 56) hq).sum (Mono.power q 112) hq).sum (c 1) hq
  have hl : Mono q (labelCost (q^403) (1+q^56+q^112)) 29 515 :=
    N.mul ((hd.times 3).sum (c 17) hq)
  exact ((hl.scale 2).sum (N.mul hr) hq).sum ((N.scale 3).mul (path_bound hq)) hq

theorem pivot_bound (hq : 1 ≤ q) (he : e ≤ 2*q^400) :
    Mono q (pivotBound e (q^56) (q^112)) 10 456 := by
  have h := (Mono.const q 1).sum (Mono.power q 56) hq
  have hu : Mono q e 2 400 := he
  have hv : Mono q (e/q^56) 2 344 := hu.quot hq
  exact (h.mul hu).add ((h.sum (Mono.power q 112) hq).mul hv)

theorem paint_bound (hq : 1 ≤ q) (he : e ≤ 2*q^400) (ht : t ≤ q^808) :
    Mono q (paintCost (q^172) (q^403) t e (q^56) (q^112)) 1602 1092 := by
  have N := Mono.power q 403
  have h := (Mono.power q 56).sum (Mono.power q 112) hq
  have hf : Mono q (flushCost (q^403) t) 53 808 :=
    (Mono.one ht).sum ((N.mul N).scale 52) hq
  have hv : Mono q (pivotBound e (q^56) (q^112)/q^172) 10 284 :=
    (pivot_bound hq he).quot hq
  exact (h.mul (cycle_bound hq)).sum (hv.mul hf) hq

theorem emit_bound (hq : 1 ≤ q) (he : e ≤ q^403) (hn : n ≤ q^403) (hi : n*i ≤ q^403) :
    Mono q (emitCost n i e) 24 806 := by
  have hh := Mono.one he
  have hh' := Mono.one hn
  have hu : emitCost n i e = e*9 + 10*(n*i)*e + 3*n*e + 2*n := by unfold emitCost; ring
  rw [hu]
  exact (((hh.times 9).sum (((Mono.one hi).scale 10).mul hh) hq).add
    ((hh'.scale 3).mul hh)).sum (hh'.scale 2) hq

theorem colour_bound (hq : 2000 ≤ q) (he : e ≤ 2*q^400)
    (hn : n ≤ q^403) (hi : n*i ≤ q^403) (ht : t ≤ q^808) :
    colourCost n i e (q^172) (q^403) t (q^56) (q^112) ≤ q^1093 := by
  have hq' : 1 ≤ q := by omega
  have he' : e ≤ q^403 := (Mono.shift (a := 2) he (by omega)).trans
    (Nat.pow_le_pow_right hq' (by decide))
  have N := Mono.power q 403
  have h := (Mono.power q 56).sum (Mono.power q 112) hq'
  have hf : Mono q (pickCost n i e (q^56+q^112)) 80 806 :=
    ((Mono.one he').times 6).sum ((h.mul (((Mono.one he').scale 21).sum (Mono.const q 4) hq')).sum
      (emit_bound hq' he' hn hi) hq') hq'
  have hx : Mono q (colourCost n i e (q^172) (q^403) t (q^56) (q^112)) 1721 1092 :=
    (((N.mul N).scale 39).sum (paint_bound hq' he ht) hq').sum hf hq'
  exact hx.shift (by omega)

end Rank2.Large.Paint
