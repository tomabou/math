import GMP.Charge.Shape
import GMP.Console.Mount

/-!
# One logarithm exponent for the corrected service

Both the one-time table preparation and each day's coordinates
are assessed with the coefficient and exponent of the supplied
checked device. All indexing rates refer to the original input width.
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

def fee (F : Thick.Device W E) (w : ℕ) := F.coefficient * (w+1)^F.exponent

theorem fee_poly (F : Thick.Device W E) : Poly (fee F) :=
  (Poly.const _).mul ((Poly.arg.add (.const 1)).pow _)

noncomputable def Degree (sys : Posts.System Tracks.Badge Y) (F : Thick.Device W E)
    (rate : ℕ → ℕ) (j : ℕ) :=
  ∀ w, Bounds.unit sys rate w + Tracks.cost w + fee F w + rate w +
    w + Console.extra + 1104 ≤ (w+2)^j

theorem degree (sys : Posts.System Tracks.Badge Y) (F : Thick.Device W E)
    (poly : Poly rate) : ∃ j, Degree sys F rate j :=
  ((((((Bounds.unit_poly sys poly).add Tracks.cost_poly).add (fee_poly F)).add
    poly).add .arg).add (.const _)).add (.const _)

theorem Degree.pays (h : Degree sys F rate j) (n : ℕ) :
    Bounds.unit sys rate (Time.width n) + Tracks.cost (Time.width n) + F.cost n +
      rate (Time.width n) + Time.width n + Console.extra + 1104 ≤ budget n j :=
  h (Time.width n)

theorem Degree.plan {V : Type} {P : Posts.Log V Tracks.Badge Y}
    (h : Degree sys F rate j)
    (shape : Bounds.Input n m (2*k+1) (cap+1)) (localInfo : Bounds.Local Tracks.Badge n m)
    (done : Bounds.Complete sys P n m (2*k+1) (cap+1) .upper)
    (eq : localInfo.charge = rate (Time.width n)) :
    let π := Bounds.account shape localInfo done
    π.opening ≤ Bounds.total n m (2*k+1) (cap+1) .upper * budget n j ∧
      π.price ≤ (Bounds.t n m (2*k+1) (cap+1)).A * budget n j := by
  have ub : Bounds.unit sys rate (Time.width n) ≤ budget n j := by
    have := h.pays n
    omega
  let π := Bounds.account shape localInfo done
  have eq' : Bounds.unit sys rate (Time.width n) =
      Bounds.openRate π.b (sys.price π.h)
        (Bounds.rate π.b (sys.price π.h) localInfo.charge) (Bounds.spaceRate π.b) +
      Bounds.queryRate π.b (sys.price π.h) localInfo.charge := by rw [eq]; rfl
  rw [eq'] at ub
  exact ⟨(Bounds.opening shape localInfo done).trans
      (Nat.mul_le_mul_left _ ((Nat.le_add_right _ _).trans ub)),
    (Bounds.price shape localInfo done).trans
      (Nat.mul_le_mul_left _ ((Nat.le_add_left _ _).trans ub))⟩

end GMP.Charge
