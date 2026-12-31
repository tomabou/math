import Rank2.OnlineBatch.Bundle
import Rank2.OnlineBatch.Shield
import Rank2.OnlineBatch.Scale
import Rank2.Large.Tuning

/-! The two charts for a successful trial use the same dimensions and
the explicitly supplied numerical scheme. -/
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Rank2.Online.Batch.SchemeEC
open Large Large.Batch.Tuning Listing
variable {c N w H D : ℕ} {u : Scheme N w H D}

@[macro_inline] def priorChartRaw (f : SchemeEC u) (m : ℕ) (I J : Type)
    (hc : 64 ≤ c) :
    EC (prior u m I J) c 64 := by
  have ht : fee (Line m) = 3 := rfl
  let p : EC (pole m I J) c 5 := EC.fst.seq (EC.snd.seq EC.fst)
  let s := f.resolvent p (scales EC.snd (by omega)) (by omega)
  exact (addE p (f.mulE (f.mulE p s (by omega)) p (by omega))
    (by omega)).mono le_rfl (by omega)

set_option maxHeartbeats 350000 in
@[noinline, nospecialize] def priorChartExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Kernel))
    (f : SchemeEC guarded.spec.scheme) (m : ℕ) (I J : Type)
    (hc : 64 ≤ c)
    (height : K → ℕ) (data : Storage (Input m I J) K) :=
  (priorChartRaw f m I J hc).run height data

@[noinline, nospecialize] def priorChartJob (guarded : Guard (Kernel))
    (f : SchemeEC guarded.spec.scheme) (m : ℕ) (I J : Type)
    (hc : 64 ≤ c) :
    EC (prior guarded.spec.scheme m I J) c 64 :=
  { run := fun height data => priorChartExec guarded f m I J hc height data
    ok := (priorChartRaw f m I J hc).ok
    same := (priorChartRaw f m I J hc).same }

@[macro_inline] def priorChart (f : SchemeEC u) (m : ℕ) (I J : Type)
    (hc : 64 ≤ c) :
    EC (prior u m I J) c 64 :=
  Guard.call (P:=fun g : Kernel =>
      SchemeEC g.scheme → EC (prior g.scheme m I J) c 64)
    (fun g f => priorChartJob g f m I J hc)
    (Kernel.mk u) f

@[macro_inline] def postChartRaw (f : SchemeEC u) (m : ℕ)
    (I J : Type) [Fintype I] [Address I] [Listing I] [Fintype J] [Address J] [Listing J]
    (hf : fee I+fee J ≤ 6) (hc : 64 ≤ c) :
    EC (post u m I J) c 320 := by
  have ht : fee (Line m) = 3 := rfl
  let p : EC (pole m I J) c 5 := EC.fst.seq (EC.snd.seq EC.fst)
  let l : EC (left m I J) c 3 := EC.fst.seq EC.fst
  let r : EC (right m I J) c 5 := EC.fst.seq (EC.snd.seq EC.snd)
  let s := f.resolvent p (scales EC.snd (by omega)) (by omega)
  let e := f.mulE l s (by omega)
  let a := f.mulE p s (by omega)
  let q := f.invE (f.mulE e r (by omega)) (by omega)
  let l' := addE l (f.mulE e p (by omega)) (by omega)
  let r' := addE r (f.mulE a r (by omega)) (by omega)
  let t := f.mulE (f.mulE r' q (by omega)) l' (by omega)
  exact (subE (f.priorChart m I J hc) t (by omega)).mono le_rfl (by omega)

set_option maxHeartbeats 350000 in
@[noinline, nospecialize] def postChartExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Kernel))
    (f : SchemeEC guarded.spec.scheme) (m : ℕ)
    (I J : Type) [Fintype I] [Address I] [Listing I] [Fintype J] [Address J] [Listing J]
    (hf : fee I+fee J ≤ 6) (hc : 64 ≤ c)
    (height : K → ℕ) (data : Storage (Input m I J) K) :=
  (postChartRaw f m I J hf hc).run height data

@[noinline, nospecialize] def postChartJob (guarded : Guard (Kernel))
    (f : SchemeEC guarded.spec.scheme) (m : ℕ)
    (I J : Type) [Fintype I] [Address I] [Listing I] [Fintype J] [Address J] [Listing J]
    (hf : fee I+fee J ≤ 6) (hc : 64 ≤ c) :
    EC (post guarded.spec.scheme m I J) c 320 :=
  { run := fun height data => postChartExec guarded f m I J hf hc height data
    ok := (postChartRaw f m I J hf hc).ok
    same := (postChartRaw f m I J hf hc).same }

@[macro_inline] def postChart (f : SchemeEC u) (m : ℕ)
    (I J : Type) [Fintype I] [Address I] [Listing I] [Fintype J] [Address J] [Listing J]
    (hf : fee I+fee J ≤ 6) (hc : 64 ≤ c) :
    EC (post u m I J) c 320 :=
  Guard.call (P:=fun g : Kernel =>
      SchemeEC g.scheme → EC (post g.scheme m I J) c 320)
    (fun g f => postChartJob g f m I J hf hc)
    (Kernel.mk u) f

end Rank2.Online.Batch.SchemeEC
