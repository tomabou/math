import GMP.Dawn.Machine
import GMP.Dawn.Invoice
import GMP.Third.Station

/-!
# Initialization with a fixed allowance for subsequent press work
-/

namespace GMP.Dawn

open GMP.Cost GMP.Panels GMP.Search GMP.Search.Ordered.Input GMP.Queries
open GMP.Panels.FrozenChart
open GMP.Tour.History (Data)

variable {W : Type}

variable {prep : Shelf.ReadWords W} {ask : Shelf.Get W} {c r : ℕ}

attribute [local irreducible] FrozenChart.pack FrozenChart.charts
attribute [local irreducible] Terrain.prepare Press.stock Press.declare prepare profile press

theorem prepare_funded (F : Thick.Device W Data)
    (works : Thick.WorksNear F ask c Tour.History.current rankBudget 2)
    (read : Shelf.WordLaw prep ask c) (funds : Press.Funding c r) :
    ∃ A : ℕ,
    ∀ {n m k cap : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
      {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
      {h : FrozenChart G s t k a} {L : Trail.Library} {w : W}
      {v : Data} {U : Plugs.Store} {cmd : Kernel.Params},
    Budget.Shape n m k → Change.Lineage G.matrix s t h.code → Routes.Named a.paths t →
    Trail.Valid h L → Shelf.Certified h ask c w v → Plugs.Materialized (k,L,h.pack.1.1) U →
    cap*(2*k+1)^2 ≤ n → cmd.1 = 2*k+1 → cmd.2.1 = cap →
    let y := prepare prep F (Delta.opening h L w v U cmd true)
    ∃ (u : Near.Contact.Base) (cs : Cluster.Store) (M : Near.Markers.Table) (R : ℕ → Node n m)
      (L' : Trail.Library) (w' : W) (d : F.D) (E₀ : h.Printer) (K : Press.Kit W)
      (fee : ℕ) (T : h.Itinerary) (ℓ : Tracks.Ledger G) (z : Delta.Room W),
      y.1 = (Shelf.static h L w v U,(u,cs,cs,cs,M),(k,cap),(Tree.capacity n m,k,0),
        h.charts.2,h.thinOrigin v.1.1,U,v,Press.blank n k K z,(h.stems L' a.rows v.1.1 w',d)) ∧
      Near.Contact.Context G s a.rows u cs v.1.1 ∧ Boundary.Prepared h R L M ∧
      Thick.Base h L' v.1.1 ∧ h.Extracts ask w' c ∧ F.Known h d ∧
      E₀.Installed K ask fee ∧ fee ≤ r*((2*k+1)*Time.width n) ∧
      E₀.Daybook K true ask c cap h.emptyBag T ℓ ∧ ℓ.time = 0 ∧
      E₀.online K true ask c h.emptyBag T (Press.blank n k K z) ∧
      ℓ.Present (Press.wall k cap true) (Tracks.span n) v ∧
      Press.advance cap k fee ≤ (4*r)*(m*Time.width n) ∧
      y.2 ≤ A*(m*Time.width n) := by
  obtain ⟨b,law⟩ := Press.sheet_cost W
  obtain ⟨q,service⟩ := Press.indexed
  obtain ⟨C,geo⟩ := Terrain.prepare_spec
  refine ⟨amount F C b q c,?_⟩
  intro n m k cap G s t a h L w v U cmd sh line named lib cert stored total len days
  let x := Delta.opening h L w v U cmd true
  have limit : cap*(2*k+1) ≤ n := (Nat.mul_le_mul_left _ (Nat.le_self_pow
    (by decide : 2 ≠ 0) (2*k+1))).trans total
  obtain ⟨u,cs,M,area,⟨R,prepared⟩,context,paid⟩ := geo (U := U) (cmd := cmd) sh lib cert
  obtain ⟨⟨L',w',valid,ext,st⟩,charge⟩ :=
    Press.stock_spec (cmd := cmd) (ε := true) sh line service read named cert stored
  have base : Thick.Base h L' v.1.1 := ⟨sh,line,valid,cert.first⟩
  obtain ⟨d,setup,known,fixed⟩ := (works base w').init
  obtain ⟨E₀,K,fee,T,ℓ,z,maker,price,day,time,daily,snap,eq,paid₀⟩ :=
    Press.ready (ε := true) law service read funds sh line named lib cert stored limit len days
  have atlas := profile_eq (L := L) (w := w) (v := v) (cmd := cmd) (U := U)
    (prep := prep) (w' := w') valid st days
  have rig := press_eq (x := x) (F := F) st h.round setup eq
  have result := prepare_eq area atlas rig
  refine ⟨u,cs,M,R,L',w',d,E₀,K,fee,T,ℓ,z,?_,context,prepared,base,ext,known,maker,price,
    day,time,daily,snap,Press.allowance sh total price,?_⟩
  · exact congrArg Prod.fst result
  exact (congrArg Prod.snd result).trans_le (bound F C b q c sh paid charge fixed paid₀)

end GMP.Dawn
