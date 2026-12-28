import GMP.Near.Replay.Profiles

/-! # Specialization to the chronological tape of GMP days -/

namespace GMP.Panels.FrozenChart.Itinerary

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Queries GMP.Near.Replay
open UMP.HI

variable {n m k d : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive} {h : FrozenChart G s t k a}
  {T : h.Itinerary} {B : h.Bag} {ε : Bool} {L : Tracks.Ledger G}

noncomputable def sequence (T : h.Itinerary) (ε : Bool) (d : ℕ) :
    GMP.Near.Replay.Path h.Badge where
  top j β := h.realToken (rowOf (T.rows j) β (d+1))
  bottom j β := h.realToken (rowOf (T.rows j) β d)
  upper j x := (T.spot j).sense ε x.row ∧ h.rank x.row = d+1
  lower j y := (T.spot j).sense ε y.row ∧ h.rank y.row = d
  value j := ((T.spot j).view ε).physical.A

theorem Travels.walk (f : T.Travels ε B L) (hd : d < k+1) :
    GMP.Near.Replay.Walk (T.sequence ε d) L.time := by
  constructor
  · intro i hi x on
    exact ⟨f.live (Nat.le_succ _) hi on.1,on.2⟩
  · intro i hi y on
    exact ⟨f.live (Nat.le_succ _) hi on.1,on.2⟩
  · intro i hi β
    obtain ⟨Y,_⟩ := f.step i hi
    exact Y.upper β hd
  · intro i hi β
    obtain ⟨Y,_⟩ := f.step i hi
    exact Y.upper β hd.le
  intro i hi x hx y hy
  obtain ⟨Y,after⟩ := f.step i hi
  simp only [sequence,after] at hx hy ⊢
  rw [((T.spot i).advance Y).action d hd x y hx.1 hy.1 hx.2 hy.2]
  exact loss_update _ _ _

theorem Travels.evaluate (f : T.Travels ε B L) (hd : d < k+1)
    {A : Grid} (init : Initial (T.sequence ε d) L.time A)
    {x y : h.Badge} {xs ys : List ℕ}
    (lx : B.sense ε x.row) (gx : h.rank x.row = d+1)
    (u : GMP.Near.Replay.Upper (T.sequence ε d) L.time A x xs)
    (ly : B.sense ε y.row) (gy : h.rank y.row = d)
    (v : GMP.Near.Replay.Lower (T.sequence ε d) L.time A y ys)
    (blank : eval A xs ys = 0) :
    (B.view ε).physical.A x y =
      (h.emptyBag.view ε).physical.A x y + eval (replay A L.time) xs ys := by
  have hx : (T.sequence ε d).upper L.time x := ⟨f.stop ▸ lx,gx⟩
  have hy : (T.sequence ε d).lower L.time y := ⟨f.stop ▸ ly,gy⟩
  simpa only [sequence,f.start,f.stop] using GMP.Near.Replay.answer (f.walk hd) init hx u hy v blank

end GMP.Panels.FrozenChart.Itinerary
