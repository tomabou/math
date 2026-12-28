import GMP.Mid.Registry
import GMP.Mid.Tariff

/-! # Unconditional service for the two-name range -/

namespace GMP.Press

open GMP.Cost GMP.Search GMP.Search.Ordered.Input GMP.Panels UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer GMP.Queries
open GMP.Near.Fixed

variable {n m k c d : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {U : Plugs.Store}
  {W : Type} {prep : Shelf.ReadWords W} {ask : Shelf.Get W} {w : W}
  {v : Tour.History.Data} {cmd : Kernel.Params}

attribute [local irreducible] FrozenChart.pack
variable {w' : W} {ε : Bool}

variable {L' : Trail.Library} {q : ℕ}

open GMP.Shell.Meta
variable {b cap fee : ℕ} {K : Kit W} {ℓ : Tracks.Ledger G}

open FrozenChart
variable {cpu : Records.TwoName (Cabinet W)} {T : h.Itinerary}
  {r j d₀ a₀ : ℕ}

open Records.Middle

theorem issue {price : ℝ}
    (read : Shelf.WordLaw prep ask c) (law : SheetCost b W)
    (service : Indexed q) (funds : Funding c r)
    (degree : Degree cpu.engine.sys cpu.fee j)
    (key : Large cpu.fee (rate b q c+4*r) c d₀ a₀ j price) :
    Shelf.Declared (f := cpu.engine.sys) .pair (cpu.dispatch (send ask)) (declare prep)
      Tracks.blank ask (Rays.engine W cpu.atRank_checked) none c d₀ a₀ j (87*price) := by
  intro n m k G s t a sh pos hs range h line named L lib w v U cert stored
  have total : Capped.cap n k*(2*k+1)^2 ≤ n :=
    Budget.middle_square sh.vertices (Nat.succ_pos _) range.1 (Outer.below_sqrt sh.short)
  obtain ⟨F,K,T,ℓ,fee,wired,start,zero,rows,book,stock,first,extra,paid⟩ :=
    launch (cmd := Shelf.policy n k) cpu law service read funds sh pos line named lib cert
      stored total rfl rfl
  let d := Records.Estimate.access cpu.fee.entries n m d₀
  refine ⟨F.batch.plan,(F.date h.emptyBag T ℓ).site,wired.registry start,d,first,
    wired.matches_start start,Nat.le_add_right _ _,?_,wired.offers start,?_⟩
  · have probe := wired.probe start v.1.1 w (Nat.le_add_left _ (d₀*batchWidth n m))
    rw [book,rows,stock] at probe
    exact probe
  have inv := paired (T := T) (L := L) (U := U) F degree sh range key zero (declare prep) w v extra paid
  have := F.balance
  exact inv.stack (by omega)

theorem two_name_program : Shelf.Conditional .pair := by
  obtain ⟨W,prep,ask,c,read⟩ := Shelf.word_engine
  obtain ⟨cpu⟩ := Records.twoName (Cabinet W)
  obtain ⟨b,law⟩ := sheet_cost W
  obtain ⟨q,service⟩ := indexed
  obtain ⟨r,funds⟩ := funding c
  obtain ⟨j,pay⟩ := degree cpu.engine.sys cpu.fee
  apply Shelf.declaration (D := cpu.dispatch (send ask)) (declare := declare prep)
    (A := Rays.engine W cpu.atRank_checked) (τ := none)
    (f := cpu.engine.sys) (r := Tracks.blank) Tracks.badge_scalar read
  intro d₀ a₀
  obtain ⟨K,nn,key⟩ := large cpu.fee (rate b q c+4*r) c d₀ a₀ j
  exact ⟨j,87*K,by positivity,issue read law service funds pay key⟩

end GMP.Press
