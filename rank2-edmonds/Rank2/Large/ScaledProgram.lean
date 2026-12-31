import Rank2.Large.Order
import Rank2.Large.Hardware

/-! At the selected dimensions, full dense panels, compact group
panels and thin materialisations have separate budgets. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.Large.Trial
open Matrix Module Run Code Scheme Polynomial

variable {d m r G : ℕ} {I J C : Type} [Fintype I] [Online.Address I] [Online.Numbered I] [Fintype J] [Online.Address J] [Fintype C] [Online.Address C]
  {R Z : ℕ[X]}

namespace Hardware
variable (u : Hardware d m r G R Z) (h : Layout m r I J C)

def kernel : LevelKernels d m (Fintype.card C) (r^1592) (AddrSet (Line m) I) where
  n := r^17
  w := r^41
  H := r^18
  D := G*(4*r^17)
  N := r^3201
  wide := r^2479
  t := r^6404
  c := r^3202
  r := u.time
  P := R
  tester := u.tester
  compact := Scheme.ofOrdinal u.square u.eliminate u.enough (k := 17) (z := 39)
    (by decide) (by decide)
  product := Online.Ordinal.product Online.Ordinal.short (r^3201) _ _ _
  unit i := .inr (.inr i)
  hi := u.compactSize h.colours
  lo := Nat.pow_le_pow_right u.one (by decide)
  outer := Nat.pow_le_pow_right u.one (by decide)

def program : Circuit d m r I J C where
  kernels := u.kernel h
  k := r^2461
  l := r^320
  steps := r^2432
  gap := 2*r^3184
  keys := Keys.make u.size
  chunks := u.chunks h.rows
  batches := u.batches
  W := r^7205
  F := r^3202
  G := G*(4*r^3201)
  full := Scheme.ofOrdinal u.square u.eliminate u.enough (k := 3201) (z := 7203)
    (by decide) (by decide)
  n := r^2478
  w := r^5578
  H := r^2479
  H' := G*(4*r^2478)
  block := Scheme.ofOrdinal u.square u.eliminate u.enough (k := 2478) (z := 5576)
    (by decide) (by decide)
  z := r^33
  diagram := Z
  aligner := u.merge
  leftMM := Online.Ordinal.product Online.Ordinal.short (r^3201) _ _ _
  rightMM := Online.Ordinal.product Online.Ordinal.short (r^3201) _ _ _

omit [Online.Address C] in
theorem fits : (u.program h).Fits := by
  refine ⟨u.terminal h.rows,u.terminal h.cols,u.slots,?_,u.allData h.rows,pow_pos u.one _,
    ?_,h.colour,pow_pos u.one _,pow_pos u.one _,?_,u.room h.colours,?_,?_,u.price h.colours,
    u.mergeSize h.colours,?_,(u.product (u.terminal h.rows) u.slots),
    (u.product (u.terminal h.cols) u.slots),
    (u.product u.slots (u.allData h.rows)),fun _ => rfl,u.reach⟩
  · rw [Keys.size]
    exact Nat.pow_le_pow_right u.one (show 2880 ≤ 3201 by decide)
  · exact Nat.pow_le_pow_right u.one (show 1592 ≤ 3201 by decide)
  · change m*2 ≤ r^16*(2*r^3184)
    rw [Nat.mul_left_comm,← pow_add,Nat.mul_comm m]
    exact Nat.mul_le_mul_left _ u.size
  · exact ((Mono.power r 2478).add (Mono.power r 2478)).shift
      ((show 2 ≤ 2000 by decide).trans u.large)
  · exact (u.compactSize h.colours).trans (Nat.pow_le_pow_right u.one (show 17 ≤ 2478 by decide))
  · exact Nat.pow_le_pow_right u.one (show 33 ≤ 2478 by decide)

omit [Online.Address C] in
theorem scaled : Scaled r (u.program h) := by
  have hu : u.time ≤ r^1 := by rw [pow_one]; exact u.limit
  refine ⟨⟨u.one,Mono.one u.size,h.colours,Mono.one hu,Mono.power r 17,Mono.power r 41,
    Mono.power r 2479,Mono.power r 3201,Mono.power r 6404⟩,
    Mono.one (Keys.size r).le,Mono.one (Fintype.card_fin _).le,rfl,Mono.power r 16,
    Mono.power r 321,Mono.power r 2461,Mono.power r 2432,le_rfl,Mono.power r 320,
    Mono.power r 5578,Mono.power r 7205,Mono.power r 2478,Mono.power r 33⟩

end Hardware
end Rank2.Large.Trial
