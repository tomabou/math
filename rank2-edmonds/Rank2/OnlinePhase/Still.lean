import Rank2.OnlinePhase.Numerical
import Rank2.Forest.StillRun
import Rank2.OnlineLocal.Contract

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePhase
open Online Online.Ordinal
open Forest Forest.Epoch Forest.Epoch.Loop UniformForest OnlineAssets OnlineSchedule
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s p t v l u r : ℕ} {f : Rates} {j : Design m n p} {U : Assets f d m p}


open Station OnlineLocal.StationRun

variable {j₀ : Design m 0 p} {Y Z : Memory m p}

noncomputable def worker (U : Assets f d m p) (j : Design m 0 p) : Worker d m p :=
  fun _ _ Y h => Still.call Y U j h

noncomputable def attempt (Y : Memory m p) (U : Assets f d m p) (j : Design m 0 p) :=
  Flow.after (Still.receive d m p) (openFirst Y U j)

variable [Field K] [DecidableEq K] {h : K → ℕ} {ξ : Station.Input d m p K}

theorem escaped (ht : Trace h (attempt Y U j₀) ξ w b .fail) :
    Trace h (run (worker U j₀) Y) ξ w b (.send Y ξ.2) := by
  intro D V no k a
  have hv := ht (Still.Outer D d m p) V (Still.stop d Y k) (Still.reply d Y k) (a,ξ)
  change (Still.call Y U j₀ k).run h (a,ξ) = _
  simpa only [attempt,Flow.after,Still.call,Still.stop,Code.run,Run.bind,Run.pure,
    Outcome.follow,Nat.add_zero,Nat.zero_add,Nat.max_zero,Nat.zero_max] using hv

theorem unchanged {y : Point m K} (ht : Trace h (attempt Y U j₀) ξ w b (.send none y)) :
    Trace h (run (worker U j₀) Y) ξ w b (.send Y ξ.2) := by
  intro D V no k a
  have hv := ht (Still.Outer D d m p) V (Still.stop d Y k) (Still.reply d Y k) (a,ξ)
  change (Still.call Y U j₀ k).run h (a,ξ) = _
  simpa only [attempt,Flow.after,Still.call,Still.reply,Still.stop,Code.run,Run.bind,Run.pure,
    Outcome.follow,Nat.add_zero,Nat.zero_add,Nat.max_zero,Nat.zero_max] using hv

theorem updated {y : Closing m 0 p K} (ht : Trace h (attempt Y U j₀) ξ w b (.send (some Z) y)) :
    Trace h (run (worker U j₀) Y) ξ w b
      (.send Z (y.1.2.1,y.1.2.2,y.2.1,y.2.2)) := by
  intro D V no k a
  have hv := ht (Still.Outer D d m p) V (Still.stop d Y k) (Still.reply d Y k) (a,ξ)
  change (Still.call Y U j₀ k).run h (a,ξ) = _
  simpa only [attempt,Flow.after,Still.call,Still.reply,Code.run,Run.bind,Run.pure,
    Outcome.follow,Nat.add_zero,Nat.zero_add,Nat.max_zero,Nat.zero_max] using hv

end Rank2.OnlinePhase

