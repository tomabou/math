import Rank2.OnlineBatch.Bundle
import Rank2.OnlineBatch.Secondary
import Rank2.OnlineBatch.Tuning
import Rank2.Large.ReplaceGrid

/-! Request charts on the ambient coordinates. Only the selected
determinant or projected denominator is constructed. -/
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Rank2.Online.Batch
open Large Large.Batch Listing
variable {c m a r N w H D : ℕ} {u : Scheme N w H D} {V : Wire}

@[noinline, nospecialize] def shifted (W : Finset (Fin m)) (hc : 64 ≤ c) :
    EC (Absolute.code W) c 12 := by
  rw [Absolute.code]
  refine EC.pair (a:=2) (b:=9) ?_ ?_
  · emit_ec
  exact EC.keep (EC.buildSet W (by change 1+3 ≤ c;omega))
    (b:=4) (by emit_ec)

@[noinline, nospecialize] def overlay (W : Finset (Fin m)) (hc : 64 ≤ c) :
    EC (Meeting.overlay W) c 7 :=
  EC.keep (EC.buildSet W (by change 1+3 ≤ c;omega))
    (b:=2) (by emit_ec)

@[macro_inline] def absolute (W : Finset (Fin m)) {p : Code V (Merge.Base m 2)}
    (e : EC p c a) (hc : 64 ≤ c) :
    EC (Absolute.applyAt W p) c (a+17) :=
  ((EC.fst.pair (EC.snd.seq e)).seq (shifted W hc)).mono le_rfl (by omega)

namespace SchemeEC
@[macro_inline] def singleChartRaw (f : SchemeEC u) (t : Registered m r)
    (I J Y : Type) [Fintype I] [Address I] [Listing I] [Fintype Y] [Address Y] [Listing Y]
    (i : Checks r) (hi : fee I ≤ 3) (hf : fee I+fee Y ≤ 6)
    (hc : Registered.charge r+512 ≤ c) :
    EC (Requests.request u t.logical I J Y i) c (Registered.charge r+401) := by
  refine EC.control ?_
  let zero : EC (Requests.zero (V:=Requests.Input m I J Y) m) c 2 := by emit_ec
  cases i with
  | inl i =>
    rw [Requests.request,Contact.three]
    refine EC.mono (a:=max (2+(1+3+1)+1)
      (max (3+(1+64+1)+1) (3+(1+320+1)+1)+1)+1) ?_ le_rfl (by omega)
    refine EC.branchI (fun _ => zero.pair (EC.fst.seq (EC.snd.seq EC.fst))) (fun _ => ?_)
    exact EC.branchI
      (fun _ => (EC.snd.seq EC.snd).pair (EC.snd.seq (f.priorChart m I Y (by omega))))
      (fun _ => (EC.snd.seq EC.snd).pair (EC.snd.seq (f.postChart m I Y hf (by omega))))
  | inr i =>
    rw [Requests.request]
    let e := (t.chosenMask (W:=Original m I J) (c:=c) i (by omega)).route
      (f:=fun F => Secondary.correction u F I J) (b:=64)
      (fun F => f.largeCorrection F I J hi (by omega))
    exact (zero.pair (EC.fst.seq e)).mono le_rfl (by omega)

set_option maxHeartbeats 350000 in
@[noinline, nospecialize] def singleChartExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Kernel))
    (f : SchemeEC guarded.spec.scheme) (t : Registered m r)
    (I J Y : Type) [Fintype I] [Address I] [Listing I] [Fintype Y] [Address Y] [Listing Y]
    (i : Checks r) (hi : fee I ≤ 3) (hf : fee I+fee Y ≤ 6)
    (hc : Registered.charge r+512 ≤ c)
    (height : K → ℕ) (data : Storage (Requests.Input m I J Y) K) :=
  (singleChartRaw f t I J Y i hi hf hc).run height data

@[noinline, nospecialize] def singleChartJob (guarded : Guard (Kernel))
    (f : SchemeEC guarded.spec.scheme) (t : Registered m r)
    (I J Y : Type) [Fintype I] [Address I] [Listing I] [Fintype Y] [Address Y] [Listing Y]
    (i : Checks r) (hi : fee I ≤ 3) (hf : fee I+fee Y ≤ 6)
    (hc : Registered.charge r+512 ≤ c) :
    EC (Requests.request guarded.spec.scheme t.logical I J Y i) c (Registered.charge r+401) :=
  { run := fun height data => singleChartExec guarded f t I J Y i hi hf hc height data
    ok := (singleChartRaw f t I J Y i hi hf hc).ok
    same := (singleChartRaw f t I J Y i hi hf hc).same }

@[macro_inline] def singleChart (f : SchemeEC u) (t : Registered m r)
    (I J Y : Type) [Fintype I] [Address I] [Listing I] [Fintype Y] [Address Y] [Listing Y]
    (i : Checks r) (hi : fee I ≤ 3) (hf : fee I+fee Y ≤ 6)
    (hc : Registered.charge r+512 ≤ c) :
    EC (Requests.request u t.logical I J Y i) c (Registered.charge r+401) :=
  Guard.call (P:=fun g : Kernel =>
      SchemeEC g.scheme → EC (Requests.request g.scheme t.logical I J Y i) c (Registered.charge r+401))
    (fun g f => singleChartJob g f t I J Y i hi hf hc)
    (Kernel.mk u) f

end SchemeEC
end Rank2.Online.Batch
