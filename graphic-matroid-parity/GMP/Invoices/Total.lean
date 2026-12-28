import GMP.Invoices.Plan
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

include short

theorem move_real (hn : 0 < n) (c : ℕ) :
    (expense n k (transport n k c) : ℝ) ≤
      ((Delta.fee c:ℝ)+1)*3^j * Budget.motion n (2*k+1) j := by
  have h := movement hn short (Nat.succ_pos _) j
  apply (Nat.cast_le.mpr (move degree n k c)).trans
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem entry_real (sh : Budget.Shape n m k) (d₀ a₀ : ℕ) :
    ((3*access cpu.fee.entries n m d₀ + a₀ + 14:ℕ) : ℝ) ≤
      (multiplier cpu.fee.entries d₀ a₀:ℝ)*3^j * Budget.scalar n (2*k+1) j := by
  apply (Nat.cast_le.mpr (entry degree sh d₀ a₀)).trans
  rw [Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (units sh.vertices short j) (Nat.cast_nonneg _)

theorem initial_real (start : F.Daily h.emptyBag ℓ) (zero : ℓ.time = 0)
    (request : Shelf.Declare W Tracks.Badge (Desk E)) (w : W) (v : Tour.History.Data)
    (le : (request.run (office h F.library w v F.store)).2 ≤ costBase b c * (m*Time.width n)) :
    (Shelf.openedCost request (F.date start.diary).site h false (Shelf.policy n k)
      F.library w v F.store : ℝ) ≤
      ((costBase b c:ℝ) + (17*8^21)*3^j) * Outer.rate n m j (2*k+1) := by
  have fresh : (F.date start.diary).site.reserve = 0 := by
    change 0 + Tracks.bank (Tracks.wall (2*k+1)) (Tracks.span n) ℓ.time = _
    rw [zero,Tracks.bank,Tour.History.no_credit,zero_add]
  unfold Shelf.openedCost
  rw [fresh,Nat.add_zero,Nat.cast_add,add_mul]
  refine add_le_add ?_ (open_bound F degree short)
  apply (Nat.cast_le.mpr le).trans
  rw [Nat.cast_mul,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Budget.width_rate n m j _) (Nat.cast_nonneg _)

end Estimate
end GMP.Records
