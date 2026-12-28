import GMP.Charge.Access
import GMP.Charge.Start
import GMP.Charge.Motion
import GMP.Panels.Schedule.Billing

/-! # One constant for all corrected batches and all their days -/

namespace GMP.Charge

open GMP.Panels GMP.Queries GMP.Structures
open GMP.Panels.FrozenChart (batchWidth)
open GMP.Records.Estimate (budget)
open GMP.Records.Middle (threes)
open GMP.Search GMP.Search.Ordered.Input

variable {W E Y : Type} {n m k cap j c r b u p g f d d₀ a₀ : ℕ}
  {F : Thick.Device W E} {sys : Posts.System Tracks.Badge Y}
  {rate : ℕ → ℕ} {K : ℝ}

structure Large (b c d₀ a₀ j : ℕ) (K : ℝ) : Prop where
  open_le : (b:ℝ) + (64*8^21+2)*3^j ≤ K
  move_le : (motor c:ℝ)*3^j ≤ K
  entry_le : (factor d₀ a₀:ℝ)*3^j ≤ K
  charge_le : 8*3^j ≤ K

theorem large (b c d₀ a₀ j : ℕ) : ∃ K, 0 ≤ K ∧ Large b c d₀ a₀ j K := by
  let u := (b:ℝ) + (64*8^21+2)*3^j
  let v := (motor c:ℝ)*3^j
  let x := (factor d₀ a₀:ℝ)*3^j
  let z := (8:ℝ)*3^j
  refine ⟨max (max u v) (max x z),?_,?_,?_,?_,?_⟩
  · exact (show 0 ≤ z by unfold z; positivity).trans ((le_max_right _ _).trans (le_max_right _ _))
  all_goals
    simp only [u,v,x,z,le_max_iff,le_refl]
    tauto

theorem invoice {t : ℕ}
    (degree : Degree sys F rate j)
    (sh : Budget.Shape n m k) (range : Shelf.Mode.Range .third n (2*k+1))
    (key : Large (b+r) c d₀ a₀ j K)
    (sizes : Bounds.Input n m (2*k+1) (Capped.cap n k+1))
    (paid : u ≤ start F n m b) (extra : p ≤ r*(m*Time.width n))
    (opens : t ≤ Bounds.total n m (2*k+1) (Capped.cap n k+1) .upper * budget n j)
    (move : g ≤ expense F n k (Capped.cap n k) c)
    (scan : f ≤ (Bounds.t n m (2*k+1) (Capped.cap n k+1)).A * budget n j) :
    Shelf.Invoice n m k j K (u+t+p) (3*access F n m d₀ + a₀ + 14) g f f := by
  have win := threes sh range
  have a := (Time.W_nonneg n).trans (Outer.width_rate sh.pairs n j (2*k+1))
  have b₁ : 0 ≤ Budget.motion n (2*k+1) j := by
    have p := win.moves j
    exact nonneg_of_mul_nonneg_right ((by positivity : (0:ℝ) ≤ (budget n j:ℝ)*(↑(2*k+1:ℕ))).trans p)
      (by positivity)
  have b₂ := Budget.scalar_nonneg n (2*k+1) j
  have r₁ := Nat.cast_nonneg (α:=ℝ) (Budget.spread n (2*k+1))
  have price := (Nat.cast_le.mpr scan).trans
    (Records.Middle.price_scale sh.vertices win.lo win.hi j m _)
  have bound := price.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right key.charge_le b₂) r₁)
  refine ⟨(degree.initial sh range sizes paid extra opens).trans
      (mul_le_mul_of_nonneg_right key.open_le a),
    (Nat.cast_le.mpr move).trans ((degree.move_real sh range c).trans
      (mul_le_mul_of_nonneg_right key.move_le b₁)),
    (degree.entry_real sh range d₀ a₀).trans (mul_le_mul_of_nonneg_right key.entry_le b₂),
    bound,bound⟩

end GMP.Charge
