import GMP.Mid.Invoice
import GMP.Mid.Launch

/-! # The opening reserve is charged on day zero -/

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

variable {E : Type} {cpu : TwoName E} {T : h.Itinerary}


theorem paired (F : h.Edition cpu (Capped.cap n k+1))
    (degree : Degree cpu.engine.sys cpu.fee j)
    (sh : Budget.Shape n m k) (range : Shelf.Mode.Range .pair n (2*k+1))
    (key : Large cpu.fee (b+4*r) c d₀ a₀ j K)
    (zero : ℓ.time = 0)
    (request : Shelf.Declare W Tracks.Badge (Desk (Thresholds.Book × E)))
    (w : W) (v : Tour.History.Data)
    (extra : F.extra h.emptyBag ≤ (4*r)*(m*Time.width n))
    (paid : (request.run (Delta.opening h L w v U (Shelf.policy n k) false)).2 ≤
      b * (m*Time.width n)) :
    Shelf.Invoice n m k j K
      (Shelf.openedCost request (F.date h.emptyBag T ℓ).site h false (Shelf.policy n k)
        L w v U)
      (3*access cpu.fee.entries n m d₀ + a₀ + 14)
      (expense n k (transport n k c)) F.batch.plan.price F.batch.plan.price := by
  have fresh : (F.date h.emptyBag T ℓ).site.reserve = F.extra h.emptyBag := by
    change F.extra h.emptyBag + Tracks.bank (Tracks.wall (2*k+1)) (Tracks.span n) ℓ.time = _
    rw [zero,Tracks.bank,Tour.History.no_credit,Nat.add_zero]
  have due := plan degree F.sizes F.batch.info F.batch.complete rfl
  apply invoice sh degree (twos sh range) F.sizes key _ due.1 due.2
  rw [fresh,Nat.add_mul]
  exact Nat.add_le_add paid extra

end Middle
end GMP.Records
