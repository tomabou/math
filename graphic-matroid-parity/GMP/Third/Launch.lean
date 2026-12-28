import GMP.Vault.Fired
import GMP.Third.Preserve
import GMP.Charge.Balance

/-! # Commissioning the corrected batch -/

namespace GMP.Third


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
variable {b cap fee : ℕ} {K : Press.Kit W} {ℓ : Tracks.Ledger G}

open FrozenChart
variable {F : Thick.Device W Tour.History.Data} {cpu : Vault.Service F} {T : h.Itinerary}
  {r j d₀ a₀ : ℕ}


theorem launch (cpu : Vault.Service F)
    (works : Thick.Works F ask c Tour.History.current rankBudget 2)
    (law : Press.SheetCost b W) (service : Press.Indexed q)
    (read : Shelf.WordLaw prep ask c) (funds : Press.Funding c r)
    (sh : Budget.Shape n m k) (pos : 0 < k)
    (line : Change.Lineage G.matrix s t h.code)
    (named : Routes.Named a.paths t) (lib : Trail.Valid h L)
    (cert : Shelf.Certified h ask c w v)
    (stored : Plugs.Materialized (k,L,h.pack.1.1) U)
    (total : cap*(2*k+1)^2 ≤ n) (len : cmd.1 = 2*k+1) (days : cmd.2.1 = cap) :
    ∃ (M : h.Station F ask c cap) (y : h.Dated F),
      M.Good h.emptyBag y ∧ y.ledger.time = 0 ∧ M.point = v.1.1 ∧ M.library = L ∧ M.store = U ∧
      Shelf.Opened (Vault.declare prep cpu.total) Tracks.blank (M.stage cpu h.emptyBag y).site
        h true cmd L w v U ∧
      (M.stage cpu h.emptyBag y).extra ≤ (4*r)*(m*Time.width n) ∧
      ((Vault.declare prep cpu.total).run (Delta.opening h L w v U cmd true)).2 ≤
        Charge.start F n m (Press.initial q c + Press.rate b q c) := by
  have bound : cap*(2*k+1) ≤ n := (Nat.mul_le_mul_left _ (Nat.le_self_pow
    (by decide : 2 ≠ 0) (2*k+1))).trans total
  let x := Delta.opening h L w v U cmd true
  obtain ⟨⟨L',w',valid,ext,st⟩,charge⟩ :=
    Press.stock_spec (cmd := cmd) (ε := true) sh line service read named cert stored
  have base : Thick.Base h L' v.1.1 := ⟨sh,line,valid,cert.first⟩
  have precise := works base w'
  obtain ⟨d,setup,known,fixed⟩ := precise.init
  obtain ⟨E₀,K,fee,T,ℓ,z,maker,price,day,time,daily,snap,eq,paid⟩ :=
    Press.ready (ε := true) law service read funds sh line named lib cert stored bound len days
  let M : h.Station F ask c cap :=
    ⟨L,lib,U,stored,v.1.1,w',L',base,d,known,cpu.total,precise,E₀,K,fee,maker,bound,pos⟩
  obtain ⟨zz,ready,today,fee₀⟩ := M.prepare day.flight daily snap
  let y : h.Dated F := ⟨T,ℓ,Press.blank n k K z,(Vault.single zz).1,v⟩
  have ok : M.Good h.emptyBag y := by
    refine ⟨day.flight,daily,snap,day.limit,?_⟩
    change Vault.Model (fun i => F.Good (T.spot i) (ℓ.pos i)) ℓ.time (Vault.single zz).1
    rw [time]
    apply Vault.first
    rw [day.flight.start,← time]
    exact today
  have e := Vault.declare_eq (x:=x) (F:=F) (cap:=cap) (box := M.box)
    (roll:=Press.blank n k K z) (labels:=(Tracks.span n,(Press.labels x).1)) (data:=v)
    (T:=Bag.cells h U a.rows) (ids:=#[]) cpu.total st h.round setup eq ready
  refine ⟨M,y,ok,time,rfl,rfl,rfl,?_,Press.allowance sh total price,?_⟩
  · refine ⟨rfl,Front.Refines.refl _,time,_,_,congrArg Prod.fst e,Press.labelled law,
        ok.complete cpu,#[],?_⟩
    change Thresholds.status n m k (cap+1) 0 (M.files y) #[] v =
      Thresholds.status n m k (cap+1) ℓ.time (M.files y) #[] v
    rw [time]
  have initial := Nat.add_le_add charge paid
  rw [← Nat.add_mul] at initial
  rw [show h.emptyBag.days = 0 from rfl, Nat.zero_mul, Nat.zero_add, Nat.mul_one] at fee₀
  refine Charge.prepaid initial fixed fee₀ ?_
  rw [e]
  dsimp only [x]
  omega

end GMP.Third
