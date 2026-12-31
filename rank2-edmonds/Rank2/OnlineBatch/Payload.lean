import Rank2.OnlineBatch.Bundle
import Rank2.OnlineBatch.Before

/-! Recover all numerical data of the selected trace, including
the terminal projected from the delayed cache. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing
variable {m c n w H D d s : ℕ} {A : Finset (Fin m)} {I J O : Type}
    [Fintype I] [Address I] [Fintype J] [Address J] [Listing J]
    [Fintype O] [Address O] [Listing O] {u : Scheme n w H D}

@[macro_inline] def Atlas.terminal (t : Atlas A) (s : ℕ)
    (hc : limit m+fee J+16 ≤ c := by decide) :
    EC (Site.terminal (J:=J) s t.logical) c 4 := by
  letI := keyed t.count t.exact_size
  letI := keyedList t.count t.exact_size
  have hfee : fee (Line A.card)=3 := by
    change @Listing.fee _ _ (keyedList t.count t.exact_size) + 1 + 1 = 3
    simp only [keyed_fee]
  refine EC.mono (a:=fee (Line A.card)+1) ?_ le_rfl (by omega)
  refine EC.tab (a:=fee J+1) (fun i => EC.tab (a:=limit m+0+1)
    (fun j => ?_) (by omega)) (by omega)
  exact t.outer (c:=c) (a:=0) i (Cache.entry s j) (fun l => cacheEntry s j l (by omega))

namespace SchemeEC

@[macro_inline] def payloadAt (f : SchemeEC u) (α : Site m I J) (t : Atlas A)
    (hc : 2*limit m+fee J+fee O+24 ≤ c := by decide) :
    EC (Site.payloadAt (d:=d) (s:=s) (O:=O) u α t.logical) c (fee O+220) := by
  let e := t.slice (c:=c) (I:=O) id (by omega)
  let l : EC (Code.seq .snd (.seq .snd .fst) : Code (α.Payload d s O) α.Frame)
      c 5 := by emit_ec
  let r : EC (Code.seq .snd (.seq .snd .snd) :
      Code (α.Payload d s O) (Cache.Tape J (Line m) s)) c 5 := by emit_ec
  let v := l.seq (f.bridge α t t (by omega))
  let w := r.seq (t.terminal s (by omega))
  let z := l.seq (f.before α t (by omega))
  exact (((EC.fst.seq e).pair ((EC.snd.seq EC.fst).pair (v.pair w))).pair z).mono
    le_rfl (by omega)

@[macro_inline] def payloadRaw (f : SchemeEC u) (α : Site m I J) (A : Finset (Fin m))
    (hc : 2*limit m+fee J+fee O+24 ≤ c := by decide) :
    EC (Site.payload (d:=d) (s:=s) (O:=O) u α A) c (fee O+241) := by
  let z := (atlas (A:=α.Payload d s O) (c:=c-6) A (by omega)).mono
    (show c-6+6 ≤ c by omega) le_rfl
  rw [Site.payload]
  refine EC.mono (a:=20+(fee O+220)+1) ?_ le_rfl (by omega)
  exact EF'.route z (fun t => f.payloadAt α t hc)

set_option maxHeartbeats 260000 in
@[noinline, nospecialize] def payloadExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Kernel))
    (f : SchemeEC guarded.spec.scheme) (α : Site m I J) (A : Finset (Fin m))
    (hc : 2*limit m+fee J+fee O+24 ≤ c)
    (height : K → ℕ) (data : Storage (α.Payload d s O) K) :=
  (payloadRaw f α A hc).run height data

@[noinline, nospecialize] def payloadJob (guarded : Guard (Kernel))
    (f : SchemeEC guarded.spec.scheme) (α : Site m I J) (A : Finset (Fin m))
    (hc : 2*limit m+fee J+fee O+24 ≤ c) :
    EC (Site.payload (d:=d) (s:=s) (O:=O) guarded.spec.scheme α A) c (fee O+241) :=
  { run := fun height data => payloadExec guarded f α A hc height data
    ok := (payloadRaw f α A hc).ok
    same := (payloadRaw f α A hc).same }

@[macro_inline] def payload (f : SchemeEC u) (α : Site m I J) (A : Finset (Fin m))
    (hc : 2*limit m+fee J+fee O+24 ≤ c := by decide) :
    EC (Site.payload (d:=d) (s:=s) (O:=O) u α A) c (fee O+241) :=
  Guard.call (P:=fun g : Kernel =>
      SchemeEC g.scheme → EC (Site.payload (d:=d) (s:=s) (O:=O) g.scheme α A) c (fee O+241))
    (fun g f => payloadJob g f α A hc)
    (Kernel.mk u) f

omit [Listing J] [Address O] [Listing O] in
theorem payload_price (u : Scheme n w H D) (α : Site m I J) (A : Finset (Fin m)) :
    AtLeast (Site.payload (d:=d) (s:=s) (O:=O) u α A) A.card :=
  Toll.route (index_price A) (fun _ => AtLeast.none _)

end SchemeEC
end Rank2.Online.Batch
