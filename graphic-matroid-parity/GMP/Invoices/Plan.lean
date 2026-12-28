import GMP.Invoices.Scale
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
variable (F : h.Study cpu) (degree : Degree cpu j) (short : ((2*k+1 : ℕ):ℝ) ≤ Time.scale n (1/8))

include degree

theorem plan :
    let T := Bounds.t n m (2*k+1) (Tracks.dates n (2*k+1))
    F.batch.plan.opening ≤ Bounds.total n m (2*k+1) (Tracks.dates n (2*k+1)) .short * budget n j ∧
      F.batch.plan.descent (k+1) ≤ T.A * (2*k+1) * budget n j := by
  have ub : Bounds.unit cpu.engine.sys cpu.fee.rate (Time.width n) ≤ budget n j := by
    have := degree (Time.width n)
    unfold budget
    omega
  let π := F.batch.plan
  change Bounds.openRate π.b (cpu.engine.sys.price π.h)
    (Bounds.rate π.b (cpu.engine.sys.price π.h) F.batch.charge) (Bounds.spaceRate π.b) +
    Bounds.queryRate π.b (cpu.engine.sys.price π.h) F.batch.charge ≤ budget n j at ub
  have op := le_trans (Nat.le_add_right _ _) ub
  have rq := le_trans (Nat.le_add_left _ _) ub
  exact ⟨(Bounds.opening F.sizes F.batch.info F.batch.complete).trans (Nat.mul_le_mul_left _ op),
    (Bounds.descent F.sizes F.batch.info F.batch.complete (k+1) (by omega)).trans
      (Nat.mul_le_mul_left _ rq)⟩

include short

theorem open_bound :
    (F.batch.plan.opening : ℝ) ≤ (17*8^21)*3^j * Outer.rate n m j (2*k+1) := by
  rw [Outer.rate_h short]
  exact (Nat.cast_le.mpr (plan F degree).1).trans (Bounds.short_cost F.sizes j)

theorem p_bound :
    (F.batch.plan.descent (k+1) : ℝ) ≤ 8*3^j *
      Budget.scalar n (2*k+1) j * Budget.spread n (2*k+1) :=
  (Nat.cast_le.mpr (plan F degree).2).trans (price_scale F.sizes.vertices short j m _)

theorem tariff :
    ((7*F.batch.plan.descent (k+1)+80:ℕ) : ℝ) ≤
      (7*(8*3^j)+80)*Budget.scalar n (2*k+1) j * Budget.spread n (2*k+1) := by
  have a := p_bound F degree short
  have f : (1:ℝ) ≤ Budget.scalar n (2*k+1) j * Budget.spread n (2*k+1) :=
    one_le_mul_of_one_le_of_one_le (price_factor F.sizes.vertices short j)
      (by exact_mod_cast Budget.spread_one (Nat.succ_pos (2*k)) (n := n))
  push_cast
  linarith only [a,f]

end Estimate
end GMP.Records
