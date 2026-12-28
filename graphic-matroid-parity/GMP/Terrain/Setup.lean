import GMP.Terrain.Bundle
import GMP.Terrain.Fee

/-!
# Static data for both orientations of the near search

The returned office is intact. The common base uses the original
preorder labels, and each consumer receives a separate cluster store.
-/

namespace GMP.Terrain

open GMP.Cost GMP.Panels GMP.Search GMP.Search.Ordered.Input

attribute [local irreducible] copy stage mark

theorem prepare_spec : ∃ A : ℕ, ∀ {W : Type} {n m k c : ℕ} {G : Instance (Fin n) (Fin m)}
    {s : UMP.Selection m} {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
    {h : FrozenChart G s t k a} {ask : Shelf.Get W} {L : Trail.Library} {w : W}
    {v : Tour.History.Data} {U : Shelf.FixedStore} {cmd : Kernel.Params},
    Budget.Shape n m k → Trail.Valid h L → Shelf.Certified h ask c w v →
    let z := Delta.opening h L w v U cmd true
    let y := prepare z
    ∃ u cs M, y.1 = (z,u,cs,cs,cs,M) ∧
      (∃ R, FrozenChart.Boundary.Prepared h R L M) ∧
      Near.Contact.Context G s a.rows u cs v.1.1 ∧
      y.2 ≤ A * (m*Time.width n) := by
  obtain ⟨A,geom⟩ := stage_spec
  obtain ⟨C,batch⟩ := mark_spec
  refine ⟨charge A C,?_⟩
  intro W n m k c G s t a h ask L w v U cmd sh lib cert
  obtain ⟨high,ord⟩ := h.sorted
  have order : ∃ rot, Tour.Realizes G (Tour.chartOn a.rows) rot (Tour.rankAt v.1.1) := by
    rw [cert.roots]
    exact cert.first
  obtain ⟨u,cs,reg,ctxt,pay⟩ := geom (P := v.1.1) h.hs h.chart ord order
  obtain ⟨eq,cp⟩ := copy_spec h L w v U cmd
  obtain ⟨same,prep,fee⟩ := batch (w := w) (v := v) (U := U) (cmd := cmd) lib
  simp only [prepare,Cost.bind,eq,frame,reg,finish,combine,same]
  exact ⟨u,cs,_,rfl,prep,ctxt,bound sh A C cp pay fee⟩

end GMP.Terrain
