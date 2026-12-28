import GMP.Mid.Combined
import GMP.Panels.Schedule.Billing

/-! # Charging one opening, all probes and the moving state -/

namespace GMP.Records

open GMP.Cost GMP.Search GMP.Search.Ordered.Input GMP.Panels UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer GMP.Queries
open GMP.Near.Fixed

variable {n m k c d : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {U : Plugs.Store}
  {W : Type} {prep : Shelf.ReadWords W} {ask : Shelf.Get W} {w : W}
  {v : Tour.History.Data} {cmd : Kernel.Params}

attribute [local irreducible] FrozenChart.pack
open GMP.Shell.Meta

variable {b cap r q : ℕ} {ℓ : Tracks.Ledger G}
open GMP.Structures
open GMP.Panels.FrozenChart (batchWidth)
open Estimate (access budget multiplier)
variable {Y : Type} {sys : Posts.System Tracks.Badge Y} {tax : Fees} {a₀ d₀ j : ℕ}
namespace Middle

open Levels
variable {kind : Kind} {p e g f u : ℕ} {K : ℝ}


theorem invoice
    (sh : Budget.Shape n m k) (degree : Degree sys tax j)
    (window : Window n m (2*k+1) cap kind)
    (sizes : Bounds.Input n m (2*k+1) (cap+1))
    (key : Large tax b c d₀ a₀ j K)
    (base : p+u ≤ b * (m*Time.width n))
    (opens : e ≤ Bounds.total n m (2*k+1) (cap+1) kind * budget n j)
    (scan : f ≤ (Bounds.t n m (2*k+1) (cap+1)).A * budget n j) :
    Shelf.Invoice n m k j K (p+e+u) (3*access tax.entries n m d₀ + a₀ + 14)
      (expense n k (transport n k c)) f f := by
  have a := (Time.W_nonneg n).trans (Outer.width_rate sh.pairs n j (2*k+1))
  have b₁ : 0 ≤ Budget.motion n (2*k+1) j := by
    have h := window.moves j
    exact nonneg_of_mul_nonneg_right ((by positivity : (0:ℝ) ≤ (budget n j:ℝ)*(↑(2*k+1:ℕ))).trans h)
      (by positivity)
  have b₂ := Budget.scalar_nonneg n (2*k+1) j
  have r := Nat.cast_nonneg (α := ℝ) (Budget.spread n (2*k+1))
  have price := (Nat.cast_le.mpr scan).trans (price_scale sh.vertices window.lo window.hi j m _)
  have bound := price.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right key.charge_le b₂) r)
  exact ⟨(initial sh window sizes base opens).trans (mul_le_mul_of_nonneg_right key.open_le a),
    (move_real sh degree window c).trans (mul_le_mul_of_nonneg_right key.move_le b₁),
    (entry_real window.lo window.hi degree sh d₀ a₀).trans
      (mul_le_mul_of_nonneg_right key.entry_le b₂),bound,bound⟩

end Middle
end GMP.Records
