import GMP.Mid.Scale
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

open GMP.Time
variable {len : ℕ} (hn : 0 < n) (lo : scale n (1/8) < (len:ℝ))
  (hi : (len:ℝ) ≤ scale n cutoff)

open Levels Classes Posts

theorem plan {V : Type} {P : Log V Tracks.Badge Y} {kind : Kind}
    (degree : Degree sys tax j) (shape : Bounds.Input n m len cap)
    (service : Bounds.Local Tracks.Badge n m) (done : Bounds.Complete sys P n m len cap kind)
    (eq : service.charge = tax.rate (Time.width n)) :
    let π := Bounds.account shape service done
    π.opening ≤ Bounds.total n m len cap kind * budget n j ∧
      π.price ≤ (Bounds.t n m len cap).A * budget n j := by
  have ub : Bounds.unit sys tax.rate (Time.width n) ≤ budget n j := by
    have := degree (Time.width n)
    unfold budget
    omega
  let π := Bounds.account shape service done
  have eq' : Bounds.unit sys tax.rate (Time.width n) =
    Bounds.openRate π.b (sys.price π.h)
      (Bounds.rate π.b (sys.price π.h) service.charge) (Bounds.spaceRate π.b) +
      Bounds.queryRate π.b (sys.price π.h) service.charge := by rw [eq]; rfl
  rw [eq'] at ub
  have op := le_trans (Nat.le_add_right _ _) ub
  have rq := le_trans (Nat.le_add_left _ _) ub
  exact ⟨(Bounds.opening shape service done).trans (Nat.mul_le_mul_left _ op),
    (Bounds.price shape service done).trans (Nat.mul_le_mul_left _ rq)⟩

include lo hi in
theorem entry_real (degree : Degree sys tax j) (sh : Budget.Shape n m k) (d₀ a₀ : ℕ) :
    ((3*access tax.entries n m d₀ + a₀ + 14:ℕ) : ℝ) ≤
      (multiplier tax.entries d₀ a₀:ℝ)*3^j * Budget.scalar n len j := by
  apply (Nat.cast_le.mpr (entry degree sh d₀ a₀)).trans
  rw [Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (units sh.vertices lo hi j) (Nat.cast_nonneg _)

end Middle
end GMP.Records
