import Rank2.OnlineBatch.Bundle
import Rank2.OnlineBatch.WalkBack

/-! Reconstruct the numerical test for one group without storing
its entire history. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing
variable {m n w H D d a s k c : ℕ} {I J O T : Type}
    [Fintype I] [Address I] [Fintype J] [Address J]
    [Fintype O] [Address O] [Listing O] [Fintype T] [Address T]
    {u : Scheme n w H D} {v : LevelKernels d m a s T}

@[macro_inline] def SchemeEC.recollectAt (f : SchemeEC u) (α : Site m I J)
    (p : Districts (Fin m)) (B : Finset (Fin m)) (i : B)
    (E : Finset (Line m)) (U : Finset J) (V : Finset (Line m))
    (G : Finset (Fin m)) (hG : G = p.logical.group i.val)
    (hc : 2*limit m+fee O+26 ≤ c := by decide) :
    EC (Site.recollectAt (d:=d) (O:=O) u α p.logical B i E U V) c (fee O+440) := by
  let t := (atlas (A:=Reporter.LineRow m) (c:=c-6) G (by omega)).mono
    (show c-6+6 ≤ c by omega) le_rfl
  let e := t.route (f:=fun s => Code.getRows (id : Unit → Unit) s.outer)
    (b:=2) (fun s => s.slice id (by change limit m+1+10 ≤ c;omega))
  let h := f.build (d:=d) (O:=O) (c:=c) α p V E U (by omega)
  let r := localCode (d:=d) (E:=E) (O:=O) (c:=c) (U:=U) G V (by omega)
  rw [Site.recollectAt,← hG]
  refine EC.mono (a:=9+(25+(1+(330+(fee O+62+1+1)+1)+1)+1)+1) ?_ le_rfl (by omega)
  exact ((EC.fst.seq (EC.snd.seq (EC.snd.seq EC.fst))).pair EC.snd).pair
    ((EC.snd.seq e).pair (EC.fst.seq (h.seq (r.seq EC.snd))))

@[macro_inline] def SchemeEC.recollectRaw (f : SchemeEC u) (α : Site m I J)
    (p : Districts (Fin m)) (B : Finset (Fin m)) (i : B) (E : Finset (Line m))
    (U : Finset J) (G : Finset (Fin m)) (hG : G = p.logical.group i.val)
    (hc : 2*limit m+fee O+50 ≤ c := by decide) :
    EC (Site.recollect (d:=d) (O:=O) u α p.logical B i E U) c (fee O+498) := by
  rw [Site.recollect]
  refine EC.mono (a:=57+(fee O+440)+1) ?_ le_rfl (by omega)
  exact EF'.route (upload (c:=c) p B (by omega))
    (fun V => f.recollectAt α p B i E U V G hG (by omega))

set_option maxHeartbeats 260000 in
@[noinline, nospecialize] def SchemeEC.recollectExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Kernel))
    (f : SchemeEC guarded.spec.scheme) (α : Site m I J)
    (p : Districts (Fin m)) (B : Finset (Fin m)) (i : B) (E : Finset (Line m))
    (U : Finset J) (G : Finset (Fin m)) (hG : G = p.logical.group i.val)
    (hc : 2*limit m+fee O+50 ≤ c)
    (height : K → ℕ) (data : Storage (α.Replay d O) K) :=
  (SchemeEC.recollectRaw f α p B i E U G hG hc).run height data

@[noinline, nospecialize] def SchemeEC.recollectJob (guarded : Guard (Kernel))
    (f : SchemeEC guarded.spec.scheme) (α : Site m I J)
    (p : Districts (Fin m)) (B : Finset (Fin m)) (i : B) (E : Finset (Line m))
    (U : Finset J) (G : Finset (Fin m)) (hG : G = p.logical.group i.val)
    (hc : 2*limit m+fee O+50 ≤ c) :
    EC (Site.recollect (d:=d) (O:=O) guarded.spec.scheme α p.logical B i E U) c (fee O+498) :=
  { run := fun height data => SchemeEC.recollectExec guarded f α p B i E U G hG hc height data
    ok := (SchemeEC.recollectRaw f α p B i E U G hG hc).ok
    same := (SchemeEC.recollectRaw f α p B i E U G hG hc).same }

@[macro_inline] def SchemeEC.recollect (f : SchemeEC u) (α : Site m I J)
    (p : Districts (Fin m)) (B : Finset (Fin m)) (i : B) (E : Finset (Line m))
    (U : Finset J) (G : Finset (Fin m)) (hG : G = p.logical.group i.val)
    (hc : 2*limit m+fee O+50 ≤ c := by decide) :
    EC (Site.recollect (d:=d) (O:=O) u α p.logical B i E U) c (fee O+498) :=
  Guard.call (P:=fun g : Kernel =>
      SchemeEC g.scheme → EC (Site.recollect (d:=d) (O:=O) g.scheme α p.logical B i E U) c (fee O+498))
    (fun g f => SchemeEC.recollectJob g f α p B i E U G hG hc)
    (Kernel.mk u) f

end Rank2.Online.Batch
