import GMP.Charge.Combined
import GMP.Depth.Advance
import GMP.Mid.Tariff

/-!
# All five charges of a corrected batch

At date zero the historical tour has no credit. The initial reserve
is therefore exactly the balance for the sequence of physical writes.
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

variable {G : Instance (Fin n) (Fin m)} {X : Type}
  {read : X → Thresholds.Book} {source : Tracks.Source X}
  {vr : Cost.View Keys.Bit read} {q : Depth.Feed X} {Z : Tracks.System X}

theorem third (degree : Degree Z F rate j)
    (sh : Budget.Shape n m k) (range : Shelf.Mode.Range .third n (2*k+1))
    (key : Large (b+4*r) c d₀ a₀ j K)
    (cfg : Depth.Batch source vr q Z G k (Capped.cap n k + 1))
    (stage : Depth.Date cfg)
    (local_eq : cfg.charge = rate (Time.width n))
    (extra : stage.extra ≤ (4*r)*(m*Time.width n))
    (zero : stage.day.date = 0) (paid : u ≤ start F n m b) :
    Shelf.Invoice n m k j K (u + cfg.plan.opening + stage.site.reserve)
      (3*access F n m d₀ + a₀ + 14) (expense F n k (Capped.cap n k) c)
      cfg.plan.price cfg.plan.price := by
  have fresh : stage.site.reserve = stage.extra := by
    change stage.extra + Tracks.bank stage.wall (Tracks.span n) stage.day.date = _
    rw [zero,Tracks.bank,Tour.History.no_credit,Nat.add_zero]
  have due := degree.plan cfg.sizes cfg.info cfg.complete local_eq
  rw [fresh]
  exact invoice degree sh range key cfg.sizes paid extra due.1 le_rfl due.2

end GMP.Charge
