import Rank2.Large.Named

/-! The rates needed for a complete trial, a pass and an accumulation of successes. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.Large.Batch
open Matrix Finset Module Run Code Scheme Polynomial Transfer Pencil

variable {d m n p r G b h : ℕ} {I J K : Type} [Field K] [DecidableEq K]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {R Z : ℕ[X]} {g : Gauge K} {z : Fin d → K} {t : Fin m → K}
  {D : Instance m I J K} {S W : Finset (Fin m)}
  {L : Matrix I (Line m) K} {u : Resources d m r G R Z} {a : Named m r}


namespace Budget
open Assemble

theorem scale (hr : 2000 ≤ r) : 2000 ≤ r^8 := hr.trans (Nat.le_self_pow (by decide) _)

theorem count (hr : 2000 ≤ r) : Mono r (colours (r^8)) 4 16 := by
  have hc := colours_le (scale hr)
  rw [← pow_mul] at hc
  exact hc

theorem error : Mono r (Paint.error (r^8)) 2 2304 := by
  unfold Paint.error
  rw [← pow_mul]
  exact (Mono.power r _).scale 2

theorem credit (hr : 2000 ≤ r) : 2*(colours (r^8) *
    ((colours (r^8)+6)*(2*Paint.error (r^8)))) ≤ r^2432 := by
  have h1 : 1 ≤ r := (by decide : 1 ≤ 2000).trans hr
  have h := count hr
  have hh := ((h.mul ((h.sum (Mono.const r 6) h1).mul (error.scale 2))).scale 2)
  have hc := hh.shift ((by decide : 320 ≤ 2000).trans hr)
  exact hc.trans (Nat.pow_le_pow_right h1 (by decide))

theorem rank : Mono r (2*(r^8)^398 + Paint.error (r^8)) 4 3184 := by
  rw [← pow_mul]
  by_cases hr : 1 ≤ r
  · exact ((Mono.power r _).scale 2).add (error.widen hr (by decide))
  · have : r = 0 := by omega
    simp [Mono, Paint.error, this]

theorem band (hr : 1 ≤ r) :
    Mono r (widthLimit (r^8) + 2*Paint.error (r^8)) 14 3184 := by
  unfold widthLimit
  rw [← pow_mul,← pow_mul]
  exact (((Mono.power r _).scale 2).sum
    ((((Mono.power r _).scale 3).sum (Mono.const r 1) hr).mul error) hr).sum
      (error.scale 2) hr

omit [DecidableEq I] [DecidableEq K] in
theorem gap (ha : a.Valid L S) (hr : 1 ≤ r) (hm : m ≤ r^3200) :
    254*r^3184 + a.F.card + 2*(2*Paint.error (r^8)) + 254*r^3184 +
      ((coords S \ coords a.W) \ a.A).card ≤ 534*r^3184 := by
  have hf := rank.from_le (ha.fixed_card hr hm)
  have hh := (band hr).from_le ha.dropped
  have hx := (Mono.power r 3184).scale 254
  exact (((hx.add hf).sum ((error.scale 2).scale 2) hr).add hx).add hh

theorem limit {X : Ground (Line m)} {j : ℕ} (hr : 2000 ≤ r)
    (hm : width m ≤ r^3200) (hj : j ≤ 8*width m) :
    reward X (coords S) (colours (r^8)) j ≤ 2304*r^3248 := by
  have hs : (coords S).card ≤ 2*width m := by
    apply (card_le_univ _).trans
    rw [line_size,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_add_left ..)
  have hc := count hr
  have hl := score_le X hs hj (show 1 ≤ colours (r^8) by unfold colours; omega)
  have hh := (((hc.scale 18).mul hc).mul (Mono.one hm)).from_le hl
  exact (hc.mul hh).scale 2

theorem tag (ha : a.Fit) (hr : 1 ≤ r) (hm : m ≤ r^3200) :
    tagCost m a.data.c ≤ 85*r^3216 := by
  have hx := Mono.one hm
  have hc : Mono r a.data.c 3 16 := le_trans (Nat.le_add_right ..) (a.slots ha)
  have ht := hc.mul (((hx.times 2).times 6).sum (Mono.const r 2) hr)
  exact (ht.add (hx.mul (((hc.times 2).times 5).sum (Mono.const r 1) hr))).sum (hx.times 12) hr

end Budget

end Rank2.Large.Batch
