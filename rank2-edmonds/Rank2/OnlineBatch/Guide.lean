import Rank2.OnlineBatch.Refresh

/-! The replacement column set and current group dictionary are
computed in one forward pass and are shared by later requests. -/
set_option autoImplicit false
namespace Rank2.Online.Batch.Districts
open Large Listing
variable {X T C U : Type} {l c : ℕ}
    [Fintype X] [Address X] [Listing X] [DecidableEq X] [Numbered X]
    [Fintype C] [Address C] [Listing C] [DecidableEq C]
    [Fintype U] [Address U] [Listing U] [DecidableEq U] [Numbered U]
    [Fintype T] [Address T] [Listing T] [DecidableEq T]

def pairView (u : Flags C U × Districts X) :=
  (Slots.view id u.1,u.2.logical)

@[noinline, nospecialize] def guide (p : Districts X) (k : Keys X U l) (M : Signs X T C)
    (F : Flags C U) (W V : Finset T) (hu : 0 < Fintype.card U)
    (hc : 3*limit (Fintype.card X)+limit (Fintype.card (C × Bool))+
      2*fee X+2*fee C+3*fee U+fee T+128 ≤ c := by decide) :
    EF' (p.logical.guide k M.logical (Slots.view id F) W V) pairView c
      (9*fee X+2*fee C+2*fee U+3*fee T+92) := by
  have h : fee (C × Bool) = fee C+1+1 := rfl
  let e := denseGroup (c:=3*fee U+fee T+16) W V F le_rfl
  unfold Zones.guide
  exact (EF'.bind (e.mono (show _ ≤ c by omega) le_rfl) (fun D =>
    (p.update k M D hu (by omega)).map (out:=pairView)
      (f:=fun z => (Slots.view id D,z)) (fun v => (D,v)) (fun _ => rfl))).mono
      le_rfl (by omega)

end Rank2.Online.Batch.Districts
