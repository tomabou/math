import Rank2.OnlineBatch.Reset

/-! Compute changed labels by traversing groups and consulting the
current pivot masks. The old partition is never rebuilt wholesale
inside the test for a single label. -/
set_option autoImplicit false
namespace Rank2.Online.Batch.Districts
open Large Listing
variable {X T C U : Type} {l c : ℕ} {E : Wire}
    [Fintype X] [Address X] [Listing X] [DecidableEq X] [Numbered X]
    [Fintype C] [Address C] [Listing C] [DecidableEq C]
    [Fintype U] [Address U] [Listing U] [DecidableEq U] [Numbered U]
    [Fintype T] [Address T]

abbrev Flags (C U : Type) [Fintype C] := Slots (C × Bool) (Finset U)

@[macro_inline] def mark (p : Districts X) (F : Flags C U)
    (hc : limit (Fintype.card (C × Bool))+fee X+fee C+fee U+12 ≤ c := by decide) :
    EC (p.logical.mark (E:=E) (Slots.view id F)) c (fee X+fee C+7) := by
  have h : fee (C × Bool) = fee C+1+1 := rfl
  refine EC.mono (a:=fee X+1+1+1+(fee (C × Bool)+1)+1) ?_ le_rfl (by omega)
  exact EC.pair (EC.buildSet p.active (by omega))
    (EC.tab (a:=limit (Fintype.card (C × Bool))+(fee U+1+1+1)+1)
      (fun i => EC.pull (p:=PutMask.buildSet) (v:=id) F i
        (fun D => EC.buildSet D (by omega))) (by omega))

@[macro_inline] def blocked (k : Keys X U l) (x : X)
    (hc : fee C+8 ≤ c := by decide) :
    EC (Zones.unavailable (C:=C) k x) c (fee C+4) := by
  have h : fee (C × Bool) = fee C+1+1 := rfl
  refine EC.mono (a:=0+1+fee (C × Bool)+1) ?_ le_rfl (by omega)
  exact EC.anyAll (a:=0) (fun _ => by emit_ec) (by omega)

@[macro_inline] def safe (p : Districts X) (k : Keys X U l) (x : X)
    (hc : fee C+14 ≤ c := by decide) :
    EC (p.logical.safe (C:=C) k x) c (limit (Fintype.card X)+1) := by
  refine p.group.useEq (a:=0) x ?_
  intro D e
  dsimp only [Zones.safe,Districts.logical]
  rw [← e]
  have h : EC (anyAllL (Zones.unavailable (C:=C) k) (ordered D)) c (fee C+4+1+1+1) := by
    refine EC.mono (c:=c-1+1) ?_ (by omega) le_rfl
    refine EC.subset D ?_ ?_
    · intro l hl
      rw [← hl]
      exact EC.anyAllL (a:=fee C+4) (fun i => blocked k i (by omega)) l (by omega)
    rw [← length_ordered]
    exact AtLeast.anyAllL _ _
  exact EC.cond (EC.atIdx EC.fst x (by omega)) (fun _ =>
      EC.cond h (fun _ => EC.flag false (by omega)) (fun _ => EC.flag true (by omega)) (by omega))
      (fun _ => EC.flag false (by omega)) (by omega)

@[noinline, nospecialize] def update (p : Districts X) (k : Keys X U l) (M : Signs X T C)
    (F : Flags C U) (hu : 0 < Fintype.card U)
    (hc : 3*limit (Fintype.card X)+limit (Fintype.card (C × Bool))+
      2*fee X+2*fee C+3*fee U+108 ≤ c := by decide) :
    EF' (p.logical.update k M.logical (Slots.view id F)) Districts.logical c
      (9*fee X+fee C+2*fee U+64) := by
  let h := (EF.collectSet (p:=p.logical.safe (C:=C) k) (c:=c)
    (a:=limit (Fintype.card X)+1) (fun x => p.safe k x (by omega)) (by omega)).runOn
      (p.mark (E:=Look.Screen C U T) F (by omega))
  exact (EF'.bind (view:=id) h (f:=fun S => (Look.listings k M.logical S).bind (p.logical.reset S))
    (fun S => EF'.bind (M.listings k S hu (by omega))
      (fun D => p.reset S D (by omega)))).mono le_rfl (by omega)

end Rank2.Online.Batch.Districts
