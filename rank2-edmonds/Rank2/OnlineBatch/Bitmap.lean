import Rank2.OnlineBatch.Program

/-! Build one bitmap from an old or refreshed frame. Membership
inside a district uses the sorted list for that district only. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing Trial.Request
variable {m c : ℕ} {I J C U : Type} [Fintype I] [Address I] [Listing I]
    [Fintype C] [DecidableEq I]

namespace Frame

@[macro_inline] def bitmap {A : Wire} (v : Frame m I J C U) (D : Finset (Fin m))
    (hc : fee I+6 ≤ c := by decide) :
    EC (prepare (W:=A) D v.logical) c (fee I+13) := by
  exact ((EC.buildSet D (by change 1+3 ≤ c;omega)).pair
    ((EC.buildSet v.W (by change 1+3 ≤ c;omega)).pair
      (EC.buildSet v.Y (by omega)))).mono le_rfl
      (by change 4+(4+(fee I+1+1+1)+1)+1 ≤ _;omega)

@[macro_inline] def hit (v : Frame m I J C U) (i : Line m)
    (hc : 9 ≤ c := by decide) :
    EC (Trial.Request.hit (I:=I) v.groups.logical i) c (limit m+4) := by
  refine EC.mono (a:=limit (Fintype.card (Fin m))+3+1) ?_ le_rfl (by rw [Fintype.card_fin])
  refine v.groups.group.useEq (a:=3) i.1 ?_
  intro D h
  dsimp only [Trial.Request.hit,Districts.logical]
  rw [← h]
  refine EC.mono (c:=c-1+1) ?_ (by omega) le_rfl
  refine EC.subset D ?_ ?_
  · intro l hl
    rw [← hl]
    exact EC.anyAllL (a:=0) (fun j => EC.atIdx EC.fst j (by omega)) l (by omega)
  rw [← length_ordered]
  exact AtLeast.anyAllL _ _

@[macro_inline] def row (v : Frame m I J C U) (i : Line m)
    (hc : limit m+9 ≤ c := by decide) :
    EC (Trial.Request.row (I:=I) v.groups.logical i) c 0 := by
  let z := v.hit (c:=c) i (by omega)
  exact EC.cond
    (EC.cond (EC.cond z (fun _ => EC.flag false (by omega))
      (fun _ => EC.flag true (by omega)) (by omega))
      (fun _ => EC.cond (EC.atIdx (EC.snd.seq EC.fst) i.1 (by omega))
        (fun _ => EC.flag false (by omega)) (fun _ => EC.flag true (by omega)) (by omega))
      (fun _ => EC.flag false (by omega)) (by omega))
    (fun _ => EC.flag false (by omega)) (fun _ => EC.flag true (by omega)) (by omega)

@[noinline, nospecialize] def compute (v : Frame m I J C U)
    (hc : limit m+fee I+16 ≤ c := by decide) :
    EC (Trial.Request.compute (I:=I) v.groups.logical) c (fee I+14) := by
  have h : fee (AddrSet (Line m) I) = 3+(fee I+3+1)+1 := rfl
  refine EC.mono (a:=4+(fee (AddrSet (Line m) I)+1)+1) ?_ le_rfl (by omega)
  refine EC.pair (EC.tab (a:=0) (fun i => v.row i (by omega)) (by change 0+3+1 ≤ c;omega))
    (EC.tab (a:=limit m+4) (fun i => ?_) (by omega))
  rcases i with i|y|i
  · exact (v.row i (by omega)).mono le_rfl (Nat.zero_le _)
  · exact (EC.atIdx (EC.snd.seq EC.snd) y (by omega)).mono le_rfl (Nat.zero_le _)
  exact v.hit i (by omega)

end Frame
end Rank2.Online.Batch
