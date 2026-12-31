import Rank2.OnlineInner.Closing
import Rank2.OnlineInner.Boot
import Rank2.OnlineInner.Root
import Rank2.OnlineInner.Lift
import Rank2.OnlineFast.Separate

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Bridge
variable {m d k L c a b : ℕ} {A B : Wire}


@[noinline,nospecialize] def openBook (S : Align) (d m k : ℕ) :
    EC (Bridge.Storage.start (d:=d) k
      (Ordinal.product S.square (size m) (Ax m) (Ax m) (Ax m))
      (Ordinal.inverse S.square (size m) (Ax m) (Ax m))) permit 1024 := by
  emit_ec [@layoutEC,loadEC,@loadedEC,@Ordinal.mul,@Ordinal.gauss]

@[noinline,nospecialize] def correctionEC (S : Align) (k : ℕ) (hk : 0 < k) (o : Fin m)
    (hd : Scene.trials m ≤ d) : EC (S.correction k hk o hd) permit 4096 := by
  have hh := S.hk
  unfold Align.correction absolute Bridge.Storage.run
  emit_ec [@closingEC,@callClock,openBook,@Ordinal.mul,@OnlineFast.avoidRun]

theorem correction_floor (S : Align) (k : ℕ) (hk : 0 < k) (o : Fin m)
    (hd : Scene.trials m ≤ d) : AtLeast (S.correction k hk o hd) m := by
  unfold Align.correction absolute Bridge.Storage.run Bridge.Storage.start
  apply AtLeast.weaken (AtLeast.seq (AtLeast.seq
    (AtLeast.pair (AtLeast.pair (AtLeast.none _)
      (AtLeast.pair (AtLeast.none _) (AtLeast.tab _))) (AtLeast.none _)) (AtLeast.none _))
    (AtLeast.none _))
  simp

def correctionRun (S : Align) (o : Fin m) (hd : Scene.trials m ≤ d) :
    EC (S.correction (frames m) (frames_pos m) o hd) (permit+1) 4098 :=
  openFrame (m:=m) (c:=permit) (a:=4096)
    (fun k h => (correctionEC S k (h.symm ▸ frames_pos m) o hd).adjust (by
      subst k
      rfl))
    (correction_floor S _ (frames_pos m) o hd)

def wrapped (S : Align) (o : Fin m) (hd : Scene.trials m ≤ d) :
    EC (wrap (S.correction (frames m) (frames_pos m) o hd)) (permit+1) 0 := by
  emit_ec [@correctionRun]

@[macro_inline] def alignPlay (S : Align) {f : WitnessPlan} (e : Plays f c a) :
    Plays (S.apply f) (permit+1+c) (a+16) := by
  intro d m
  unfold Align.apply
  refine (EC.branchD (fun hm => EC.branchD (fun hd =>
    ((e d m).mono (Nat.le_add_left _ _) le_rfl).keep
      ((wrapped S ⟨0,hm⟩ hd).mono (Nat.le_add_right _ _) le_rfl))
    (fun _ => (e d m).mono (Nat.le_add_left _ _) le_rfl))
    (b:=8) (fun _ => ?_)).up (by omega)
  exact (show EC (Code.pair (.flag false) (Scene.zero m) : Internal.Solver d m)
    permit 8 by emit_ec).mono (by omega) le_rfl

end Rank2.OnlineInner
