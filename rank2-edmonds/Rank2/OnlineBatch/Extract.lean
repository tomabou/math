import Rank2.OnlineBatch.Search

/-! Reify the discovered groups as a mask. Repeated labels cause
repeated charged reads and never an uncharged membership search. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing
variable {m c : ℕ} {W : Wire}

@[macro_inline] def inGroup (p : Districts (Fin m)) (i j : Fin m)
    (hc : 8 ≤ c := by decide) :
    EC (anyAllL (fun k => Flow.matchKey (W:=W) k i) (ordered (p.logical.group j)))
      c (limit m+4) := by
  refine EC.mono (c:=c-1+1) (a:=limit (Fintype.card (Fin m))+(1+1+1)+1)
    ?_ (by omega) (by rw [Fintype.card_fin])
  refine EC.fetch (i:=p.logical.group j) (fun _ => p.group.read j)
    rfl (p.group.work j) (p.group.peak j) ?_
  intro G hG
  rw [← hG]
  refine EC.subset G (fun l hl => ?_) ?_
  · rw [← hl]
    refine EC.anyAllL (a:=0) (fun _ => ?_) l (by omega)
    emit_ec
  rw [← length_ordered]
  exact AtLeast.anyAllL _ _

@[macro_inline] def inList (p : Districts (Fin m)) (l : List (Fin m)) (i : Fin m)
    (hc : limit m+9 ≤ c := by decide) :
    EC (Site.inList (W:=W) p.logical l i) c (limit m+5) :=
  EC.anyAllL (fun j => inGroup p i j (by omega)) l hc

@[macro_inline] def extract (p : Districts (Fin m)) (o : Answer m)
    (hc : limit m+10 ≤ c := by decide) :
    EF (Site.extract (W:=W) p.logical o) c 5 := by
  cases o with
  | found l =>
    rw [Site.extract]
    let t := EF.collectSet (p:=Site.inList (W:=W) p.logical l) (a:=limit m+5) (c:=c)
      (fun i => inList p l i (by change limit m+9 ≤ c-1;omega))
      (by change limit m+5+1+4 ≤ c;omega)
    exact t.map (f:=some) some (fun _ => rfl)
  | _ =>
    simp only [Site.extract]
    exact (EF.ret none).mono le_rfl (by decide)

end Rank2.Online.Batch
