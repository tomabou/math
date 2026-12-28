import GMP.Dated.Recorded

/-!
# Initial and subsequent preparation under the press invariant
-/

namespace GMP.Dated

open GMP.Panels GMP.Cost GMP.Queries GMP.Search GMP.Search.Ordered.Input
open GMP.Panels.FrozenChart
open GMP.Tour.History (Data)

attribute [local irreducible] FrozenChart.pack FrozenChart.charts
attribute [local irreducible] Near.Atlas.prepare Tour.Quick.prepare prepare

theorem prepare_spec : ∃ r C e D : ℕ,
    ∀ {W : Type} {F : Thick.Device W Data} {n m k c cap : ℕ}
      {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
      {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
      {h : FrozenChart G s t k a} {ask : Shelf.Get W}
      {L L' : Trail.Library} {R : ℕ → Node n m} {M : Near.Markers.Table}
      {P P' : Tour.Points} {w : W} {d : F.D} {B : h.Bag} {T : h.Itinerary}
      {ℓ : Tracks.Ledger G} {v : Data} {roll : Press.Roll W}
      {E₀ : h.Printer} {O : Press.Kit W},
    Budget.Shape n m k → Boundary.Prepared h R L M →
    Thick.NearAccurate F ask c Tour.History.current rankBudget 2 h L' P' w →
    F.Known h d → T.Travels true B ℓ →
    E₀.online O true ask c B T roll →
    ℓ.Present (Press.wall k cap true) (Tracks.span n) v → ℓ.time ≤ cap →
    let head := (Tree.capacity n m,k,ℓ.time)
    let kit := (h.stems L' a.rows P' w,d)
    let y := prepare F (head,(M,h.charts.2),h.thinOrigin P,v,roll,kit)
    ∃ q z s', y.1 = (q,head,(M,h.charts.2),h.thinOrigin P,(kit,z),s',roll) ∧
      EntryList.Primed h M P roll.2.2.1 ℓ.time q ∧
      F.Good B (ℓ.pos ℓ.time) z ∧ s'.1 = v ∧
      Tour.ReadsRank (Tour.room n m) r (Tour.Quick.rank s') (ℓ.pos ℓ.time) ∧
      y.2 ≤ charge F n k cap C e D := by
  obtain ⟨r,C,e,D,ok⟩ := prepare_recorded
  refine ⟨r,C,e,D,?_⟩
  intro W F n m k c cap G s t a h ask L L' R M P P' w d B T ℓ v roll E₀ O
    sh prepared correct known day reg snap small
  have trace : T.Recorded B.days roll.2.2.1 := by
    rw [← day.time]
    refine Printer.Trace.recorded (E₀ := E₀) ?_ day
    rw [day.time]
    exact reg.2.2.1
  exact ok (P := P) (roll := roll) sh prepared correct known day trace reg.2.2.2 snap small

end GMP.Dated
