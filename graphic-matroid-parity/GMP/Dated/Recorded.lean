import GMP.Dated.Invoice
import GMP.Third.Station

/-!
# Validating all results from the same preparation

The tape and the delta room suffice for checking the daily
coordinates. The press invariant will supply these two facts.
-/

namespace GMP.Dated

open GMP.Panels GMP.Cost GMP.Queries GMP.Search GMP.Search.Ordered.Input
open GMP.Panels.FrozenChart
open GMP.Tour.History (Data)

attribute [local irreducible] FrozenChart.pack FrozenChart.charts
attribute [local irreducible] Near.Atlas.prepare Tour.Quick.prepare prepare

theorem prepare_recorded : ∃ r C e D : ℕ,
    ∀ {W : Type} {F : Thick.Device W Data} {n m k c cap : ℕ}
      {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
      {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
      {h : FrozenChart G s t k a} {ask : Shelf.Get W}
      {L L' : Trail.Library} {R : ℕ → Node n m} {M : Near.Markers.Table}
      {P P' : Tour.Points} {w : W} {d : F.D} {B : h.Bag} {T : h.Itinerary}
      {ℓ : Tracks.Ledger G} {v : Data} {roll : Press.Roll W},
    Budget.Shape n m k → Boundary.Prepared h R L M →
    Thick.NearAccurate F ask c Tour.History.current rankBudget 2 h L' P' w →
    F.Known h d → T.Travels true B ℓ →
    T.Recorded B.days roll.2.2.1 → Delta.State B true ask c roll.2.2.2 →
    ℓ.Present (Press.wall k cap true) (Tracks.span n) v → ℓ.time ≤ cap →
    let head := (Tree.capacity n m,k,ℓ.time)
    let kit := (h.stems L' a.rows P' w,d)
    let y := prepare F (head,(M,h.charts.2),h.thinOrigin P,v,roll,kit)
    ∃ q z s', y.1 = (q,head,(M,h.charts.2),h.thinOrigin P,(kit,z),s',roll) ∧
      EntryList.Primed h M P roll.2.2.1 ℓ.time q ∧
      F.Good B (ℓ.pos ℓ.time) z ∧ s'.1 = v ∧
      Tour.ReadsRank (Tour.room n m) r (Tour.Quick.rank s') (ℓ.pos ℓ.time) ∧
      y.2 ≤ charge F n k cap C e D := by
  obtain ⟨r,C,e,fast⟩ := Tour.Quick.fast
  obtain ⟨D,ready⟩ := EntryList.prepare
  refine ⟨r,C,e,D,?_⟩
  intro W F n m k c cap G s t a h ask L L' R M P P' w d B T ℓ v roll
    sh prepared ok known day trace valid snap small
  let head := (Tree.capacity n m,k,ℓ.time)
  let kit := (h.stems L' a.rows P' w,d)
  obtain ⟨z,same,good,price⟩ :=
    ok.prepare known day trace valid day.today (on_rank snap)
  have time : head.2.2 = B.days := day.time
  have eq : (F.prepare.run (Vault.today kit roll head.2.2 v)).1 =
      (Vault.today kit roll head.2.2 v,z) := by
    rw [time]
    exact same
  have fee : (F.prepare.run (Vault.today kit roll head.2.2 v)).2 ≤
      F.cost n * Thick.radix n * (head.2.2*(k+1)+1) := by
    rw [time]
    exact price
  obtain ⟨aligned,reader,quick⟩ := fast sh snap
  obtain ⟨primed,bill⟩ := ready prepared roll.2.2.1 ℓ.time P
  have result := prepare_eq eq (M,h.charts.2) (h.thinOrigin P)
  refine ⟨_,z,_,congrArg Prod.fst result,primed,good,aligned,reader,?_⟩
  exact (congrArg Prod.snd result).trans_le (bound F C e D sh small bill fee quick)

end GMP.Dated
