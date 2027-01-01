import FastLDMI.Blocking.Pipe.Scalar.ScreenTime

/-! The rounded grid has one full slab exactly equal to group times number of successes. Both individual diagonal costs and rectangular sweep overhead fit the same price. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

open Activation Pointer
namespace Mosaic
variable {N ℓ steps group width height : ℕ}
  {i' j' : Fin N} {row col : Fin n} {lane : Fin ℓ}
  {P R S T H Z : Finset (Fin N)}
  {M : Table N K} {p q χ : CursorMap n}

variable {l : Layout n ℓ N} {D : Finset (Fin ℓ)}

theorem side_eq (d : Curve.Sizes) (h : Curve.Balanced d) :
    d.side = d.successes*d.group := by
  apply Nat.eq_of_mul_eq_mul_right h.top
  rw [h.slabs,mul_assoc,h.grouped,mul_comm,h.lines]

theorem group_pos (h : Curve.Balanced d) : 0 < d.group :=
  h.batch ▸ Nat.mul_pos h.positive h.top

theorem side_pos (h : Curve.Balanced d) : 0 < d.side := by
  rw [side_eq d h]
  exact Nat.mul_pos h.successesPos (group_pos h)

theorem work_account (a : Rates x C d) (h : 0 < x.base) :
    d.capacity*d.capacity*d.localRank ≤ account x C := by
  refine le_trans (Nat.le_mul_of_pos_right _ h) ?_
  rw [a.ceiling]
  exact Nat.le_mul_of_pos_left _ (by omega : 0 < C+2000)

theorem product_rate (a : Rates x C d) (h : 0 < x.base) :
    d.group*d.side*d.localRank ≤ checkCost x C*d.successes := by
  have b := a.shape
  apply (Nat.mul_le_mul_right_iff (Nat.mul_pos b.successesPos b.top)).mp
  rw [show checkCost x C * d.successes * (d.successes*d.levels) =
    checkCalls d * checkCost x C by unfold checkCalls;ring,a.checkPay]
  refine le_trans ?_ (work_account a h)
  have e : d.group*d.successes ≤ d.capacity := by
    rw [mul_comm,← side_eq d b]
    exact (Nat.le_mul_of_pos_right _ b.top).trans b.slabs.le
  rw [show d.group*d.side*d.localRank*(d.successes*d.levels) =
      (d.group*d.successes)*(d.side*d.levels)*d.localRank by ring,b.slabs]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ e)

theorem price_scale (a : Rates x C d) (h : 0 < x.base) :
    Inquiry.scale d.group d.side d.localRank ≤ 8*(checkCost x C*d.successes) := by
  have b := a.shape
  have l (i : ℕ) (e : 0 < i) : i+1 ≤ 2*i := by omega
  have y := Nat.mul_le_mul (Nat.mul_le_mul (l _ (group_pos b))
    (l _ (side_pos b))) (l _ b.localPos)
  refine le_trans y (le_trans (le_of_eq ?_) (Nat.mul_le_mul_left 8 (product_rate a h)))
  ring

end Mosaic

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
