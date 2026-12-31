import Rank2.OnlineInner.Turn
import Rank2.OnlineInner.Lift
import Rank2.OnlineFast.Separate

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Bridge Internal.Bridge.Storage
variable {m d k L c a b : ℕ} {A B : Wire}


/-! Compiler boundaries for the two large bodies of the frame loop.
Only the position and the encoded subroutines are supplied at runtime. -/
@[noinline, nospecialize] def guardedChoice (q : Guard (Avoid d m))
    (e : EC q.spec permit 512) (r : Fin m) :
    EC (choose (k:=k) q.spec r) permit 576 := chooseEC e r

@[macro_inline] def callChoice {q : Avoid d m} (e : EC q permit 512) (r : Fin m) :
    EC (choose (k:=k) q r) permit 576 :=
  Guard.call (P:=fun q => EC q permit 512 → EC (choose (k:=k) q r) permit 576)
    (fun q h => guardedChoice q h r) q e

@[noinline, nospecialize] def guardedTurn (F : Guard (Book.Rebuild m k))
    (q : Guard (Avoid d m)) (Q : Guard (Continue d m k))
    (e : EC F.spec permit 0) (f : EC q.spec permit 512) (i : Fin k) (r : Fin m)
    (g : Unit → EC Q.spec permit 1024) :
    EC (turn F.spec q.spec i r Q.spec) permit 640 := by
  unfold turn Bridge.Storage.branch
  exact ((callChoice f r).keep ((inspectEC r).keep
    ((EC.snd.seq EC.fst).cond (fun _ => reportEC e r)
      (fun _ => EC.fst.seq ((pushEC i r).seq (g ())))))).up (by decide)

@[macro_inline] def callTurn {F : Book.Rebuild m k} {q : Avoid d m} {Q : Continue d m k}
    (e : EC F permit 0) (f : EC q permit 512) (i : Fin k) (r : Fin m)
    (g : Unit → EC Q permit 1024) : EC (turn F q i r Q) permit 640 := by
  have u := guardedTurn (Guard.wrap F) (Guard.wrap q) (Guard.wrap Q)
    (e.adjust (Guard.spec_wrap F).symm) (f.adjust (Guard.spec_wrap q).symm) i r
    (fun _ => (g ()).adjust (Guard.spec_wrap Q).symm)
  exact u.adjust (by simp only [Guard.spec_wrap])

@[noinline, nospecialize] def clockwork (F : Guard (Book.Rebuild m k))
    (q : Guard (Avoid d m)) (e : EC F.spec permit 0) (f : EC q.spec permit 512)
    (hk : 0 < k) (o : Fin m) :
    EC (align F.spec q.spec hk o) permit 1024 :=
  OnlineLocal.rangeLoop m
    (P:=fun l => ∀ n : ℕ, n = l.length → EC (roll F.spec q.spec hk o l) permit 1024)
    (fun _ _ _ => by rw [roll]; emit_ec)
    (fun r l ih n hn => by
      have h : n-1 = l.spec.length := by rw [hn,List.length_cons];omega
      rw [roll]
      simp only [← h]
      exact (EC.branchI
        (fun _ => (refreshEC e).seq (callTurn e f _ r (fun _ => ih () (n-1) h)))
        (fun _ => callTurn e f _ r (fun _ => ih () (n-1) h))).up (by decide))
    m List.length_finRange.symm

@[macro_inline] def callClock {F : Book.Rebuild m k} {q : Avoid d m}
    (e : EC F permit 0) (f : EC q permit 512) (hk : 0 < k) (o : Fin m) :
    EC (align F q hk o) permit 1024 :=
  (clockwork (Guard.wrap F) (Guard.wrap q)
    (e.adjust (Guard.spec_wrap F).symm) (f.adjust (Guard.spec_wrap q).symm) hk o).adjust
      (by simp only [Guard.spec_wrap])

end Rank2.OnlineInner
