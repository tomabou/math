import GMP.Mid.Transition
import GMP.Press.Origin

/-! # Initial two-name search -/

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


noncomputable def edition (cpu : Records.TwoName (Cabinet W))
    (ask : Shelf.Get W) (c fee : ℕ) (E₀ : h.Printer) (K : Kit W)
    (sh : Budget.Shape n m k) (pos : 0 < k) (bound : cap*(2*k+1) ≤ n)
    (lib : Trail.Valid h L) (stored : Plugs.Materialized (k,L,h.pack.1.1) U) :
    h.Edition cpu (cap+1) :=
  ⟨E₀.cabinet K false ask c,fun B => advance (cap-B.days) k fee,E₀,pos,sizes sh bound,
    L,lib,U,stored,a.rows,h.chart⟩

theorem launch (cpu : Records.TwoName (Cabinet W))
    (law : SheetCost b W) (service : Indexed q)
    (read : Shelf.WordLaw prep ask c) (funds : Funding c r)
    (sh : Budget.Shape n m k) (pos : 0 < k)
    (line : Change.Lineage G.matrix s t h.code)
    (named : Routes.Named a.paths t) (lib : Trail.Valid h L)
    (cert : Shelf.Certified h ask c w v)
    (stored : Plugs.Materialized (k,L,h.pack.1.1) U)
    (total : cap*(2*k+1)^2 ≤ n) (len : cmd.1 = 2*k+1) (days : cmd.2.1 = cap) :
    ∃ (F : h.Edition cpu (cap+1)) (K : Kit W) (T : h.Itinerary)
        (ℓ : Tracks.Ledger G) (fee : ℕ),
      F.Wired K ask c fee ∧ F.deck K ask c h.emptyBag T ℓ ∧ ℓ.time = 0 ∧
      F.rows = a.rows ∧ F.library = L ∧ F.store = U ∧
      Shelf.Opened (declare prep) Tracks.blank (F.date h.emptyBag T ℓ).site h false cmd L w v U ∧
      F.extra h.emptyBag ≤ (4*r)*(m*Time.width n) ∧
      ((declare prep).run (Delta.opening h L w v U cmd false)).2 ≤
        rate b q c * (m*Time.width n) := by
  have bound : cap*(2*k+1) ≤ n := (Nat.mul_le_mul_left _ (Nat.le_self_pow
    (by decide : 2 ≠ 0) (2*k+1))).trans total
  obtain ⟨E₀,K,fee,T,ℓ,y,maker,price,day,time,daily,snap,eq,paid⟩ :=
    ready (ε := false) law service read funds sh line named lib cert stored bound len days
  let F := edition cpu ask c fee E₀ K sh pos bound lib stored
  have line : F.Wired K ask c fee := ⟨sh,bound,maker,rfl,fun _ => rfl⟩
  refine ⟨F,K,T,ℓ,fee,line,day,time,rfl,rfl,rfl,?_,?_,paid⟩
  · refine ⟨rfl,Front.Refines.refl _,time,_,_,eq,labelled law,?_⟩
    rw [Edition.Wired.wall] at snap
    refine ⟨(blank n k K y,Bag.cells h U a.rows),#[],v,⟨line.read.mpr daily,rfl⟩,snap,?_⟩
    change beginAt n m k cap K y (Bag.cells h U a.rows) v =
      Thresholds.status n m k (cap+1) ℓ.time (blank n k K y,Bag.cells h U a.rows) #[] v
    rw [time]
    rfl
  exact allowance sh total price

end GMP.Press
