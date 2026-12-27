import WLMI.ThreadBits.Growing
import WLMI.ThreadBits.Start

/-! # Initialization has a polynomial cost in the single upper bound -/
noncomputable section
namespace WLMI.ThreadBits
open WLMI.ProductBits

macro "poly_bound" : tactic => `(tactic|
  repeat' first | exact Poly.id | apply Poly.const | apply Poly.add | apply Poly.mul |
    apply Poly.sup | apply Poly.pow)

namespace Start
variable {K : Type} [Field K] [DecidableEq K] {n r k : ℕ}

def major (Q : MM.Square) (k : ℕ) :=
  let fee := fun h b => b+(h+1)*Fixed.rate Q.rule*(Fixed.size Q.rule+k+1)
  let g := fun a b => a*(b+k+a)
  let h := 2*(k+k)
  let z := g h (k+k+k+k+k+k)
  max (fee (k+k) k) (fee h (3*(z+g (h+h) z+h+k+1)))

theorem major_poly (Q : MM.Square) : Poly (major Q) := by
  unfold major
  poly_bound

theorem price_le (C : Machine K) (Q : MM.Square)
    (hr : r ≤ k) (hn : n ≤ k) (hl : C.g.loss ≤ k) :
    price C Q n r k k ≤ major Q k := by
  unfold price fee check Inverse.price Product.fee Inverse.cap Inverse.width
    PivotBits.budget totalSize major
  dsimp only
  gcongr

end Start
end WLMI.ThreadBits
