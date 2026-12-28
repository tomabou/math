import GMP.Invoices.Total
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

variable {b : ℕ} {ℓ : Tracks.Ledger G}
open GMP.Structures
open GMP.Panels.FrozenChart
variable {E : Type} {cpu : Machine E} {a₀ d₀ j : ℕ}
namespace Estimate

structure Large (cpu : Machine E) (b c d₀ a₀ j : ℕ) (K : ℝ) : Prop where
  open_le : (costBase b c:ℝ) + (17*8^21)*3^j ≤ K
  move_le : ((Delta.fee c:ℝ)+1)*3^j ≤ K
  entry_le : (multiplier cpu.fee.entries d₀ a₀:ℝ)*3^j ≤ K
  tax_le : 7*(8*3^j)+80 ≤ K
  charge_le : 8*3^j ≤ K

theorem large (cpu : Machine E) (b c d₀ a₀ j : ℕ) : ∃ K, 0 ≤ K ∧ Large cpu b c d₀ a₀ j K := by
  let u := (costBase b c:ℝ) + (17*8^21)*3^j
  let v := ((Delta.fee c:ℝ)+1)*3^j
  let x := (multiplier cpu.fee.entries d₀ a₀:ℝ)*3^j
  let y := (7:ℝ)*(8*3^j)+80
  let z := (8:ℝ)*3^j
  refine ⟨max (max (max u v) (max x y)) (max z 0),?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [u,v,x,y,z,le_max_iff,le_refl] <;> tauto

variable {K : ℝ} (F : h.Study cpu) (degree : Degree cpu j)
  (short : ((2*k+1 : ℕ):ℝ) ≤ Time.scale n (1/8)) (key : Large cpu b c d₀ a₀ j K)

include degree short key

theorem invoice (sh : Budget.Shape n m k) (start : F.Daily h.emptyBag ℓ) (zero : ℓ.time = 0)
    (request : Shelf.Declare W Tracks.Badge (Desk E)) (w : W) (v : Tour.History.Data)
    (le : (request.run (office h F.library w v F.store)).2 ≤ costBase b c * (m*Time.width n)) :
    Shelf.Invoice n m k j K
      (Shelf.openedCost request (F.date start.diary).site h false (Shelf.policy n k)
        F.library w v F.store)
      (3*access cpu.fee.entries n m d₀ + a₀ + 14)
      (expense n k (transport n k c))
      (7*F.batch.plan.descent (k+1)+80) (F.batch.plan.descent (k+1)) := by
  have a := (Time.W_nonneg n).trans (Outer.width_rate sh.pairs n j (2*k+1))
  have b₁ : 0 ≤ Budget.motion n (2*k+1) j := by
    rw [Budget.motion_h short,Budget.hMove]
    have := Time.scale_nonneg n (1/64)
    have := Time.W_nonneg n
    positivity
  have b₂ := Budget.scalar_nonneg n (2*k+1) j
  have r := Nat.cast_nonneg (α := ℝ) (Budget.spread n (2*k+1))
  exact ⟨(initial_real F degree short start zero request w v le).trans
      (mul_le_mul_of_nonneg_right key.open_le a),
    (move_real degree short sh.vertices c).trans (mul_le_mul_of_nonneg_right key.move_le b₁),
    (entry_real degree short sh d₀ a₀).trans (mul_le_mul_of_nonneg_right key.entry_le b₂),
    (tariff F degree short).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right key.tax_le b₂) r),
    (p_bound F degree short).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right key.charge_le b₂) r)⟩

end Estimate
end GMP.Records
