import Rank2.OnlineBatch.Bundle
import Rank2.OnlineBatch.Shield
import Rank2.OnlineBatch.Source
import Rank2.OnlineBatch.Pin

/-! Reconstruction of the numerical chart at the start of a round.
Every diagonal entry uses the measured support, and the pivot and all
matrix products use the ordinal kernels. -/
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Rank2.Online.Batch
open Large Large.Batch Listing
variable {N w H D c m : ℕ} {u : Scheme N w H D}

@[noinline, nospecialize] def pack (d n p m : ℕ) (hc : 32 ≤ c) :
    EC (InitialData.pack d n p m) c 19 := by emit_ec

@[noinline, nospecialize] def diagonal (n p : ℕ) (S : Finset (Fin m))
    (hc : 32 ≤ c) : EC (Evaluate.diagonal n p S) c 9 := by
  exact EC.keep (EC.buildSet S (by change 1+3 ≤ c;omega))
    (b:=4) (by emit_ec)

namespace SchemeEC

@[macro_inline] def evaluateRaw (f : SchemeEC u) (n p : ℕ) (S : Finset (Fin m))
    (hc : 32 ≤ c) :
    EC (Evaluate.code u n p S) c 512 := by
  have hn : fee (Fin n) = 1 := rfl
  have hp : fee (Fin p) = 1 := rfl
  have ht : fee (Line m) = 3 := rfl
  let b : EC (Code.seq .fst .fst : Code (Evaluate.Input n p m) (Rect n p)) c 3 :=
    EC.fst.seq EC.fst
  let l : EC (Code.seq .fst (.seq .snd .fst) :
      Code (Evaluate.Input n p m) (Mat (Fin n) (Line m))) c 5 :=
    EC.fst.seq (EC.snd.seq EC.fst)
  let r : EC (Code.seq .fst (.seq .snd .snd) :
      Code (Evaluate.Input n p m) (Mat (Line m) (Fin p))) c 5 :=
    EC.fst.seq (EC.snd.seq EC.snd)
  let z := ident (A:=Evaluate.Input n p m) (c:=c) (Line m) (by omega)
  let t := f.mulE l (Batch.diagonal n p S hc) (by omega)
  let a := addE b (f.mulE t r (by omega)) (by omega)
  let q := f.invE a (by omega)
  let o := subE z z (by omega)
  let e := f.mulE r q (by omega)
  let x := subE l (f.mulE a (f.mulE q l (by omega)) (by omega)) (by omega)
  let y := subE o (f.mulE e l (by omega)) (by omega)
  let v := subE r (f.mulE e a (by omega)) (by omega)
  exact (x.pair (y.pair v)).mono le_rfl (by omega)

set_option maxHeartbeats 350000 in
@[noinline, nospecialize] def evaluateExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Kernel))
    (f : SchemeEC guarded.spec.scheme) (n p : ℕ) (S : Finset (Fin m))
    (hc : 32 ≤ c)
    (height : K → ℕ) (data : Storage (Evaluate.Input n p m) K) :=
  (evaluateRaw f n p S hc).run height data

@[noinline, nospecialize] def evaluateJob (guarded : Guard (Kernel))
    (f : SchemeEC guarded.spec.scheme) (n p : ℕ) (S : Finset (Fin m))
    (hc : 32 ≤ c) :
    EC (Evaluate.code guarded.spec.scheme n p S) c 512 :=
  { run := fun height data => evaluateExec guarded f n p S hc height data
    ok := (evaluateRaw f n p S hc).ok
    same := (evaluateRaw f n p S hc).same }

@[macro_inline] def evaluate (f : SchemeEC u) (n p : ℕ) (S : Finset (Fin m))
    (hc : 32 ≤ c) :
    EC (Evaluate.code u n p S) c 512 :=
  Guard.call (P:=fun g : Kernel =>
      SchemeEC g.scheme → EC (Evaluate.code g.scheme n p S) c 512)
    (fun g f => evaluateJob g f n p S hc)
    (Kernel.mk u) f

@[macro_inline] def initialRaw (f : SchemeEC u) (d n p : ℕ) (S : Finset (Fin m))
    (hc : 32 ≤ c) :
    EC (InitialData.code u d n p S) c 540 :=
  EC.fst.pair ((EC.snd.seq (EC.snd.seq EC.snd)).pair
    ((pack d n p m hc).seq (f.evaluate n p S hc)))

set_option maxHeartbeats 350000 in
@[noinline, nospecialize] def initialExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Kernel))
    (f : SchemeEC guarded.spec.scheme) (d n p : ℕ) (S : Finset (Fin m))
    (hc : 32 ≤ c)
    (height : K → ℕ) (data : Storage (SearchInput d n p m) K) :=
  (initialRaw f d n p S hc).run height data

@[noinline, nospecialize] def initialJob (guarded : Guard (Kernel))
    (f : SchemeEC guarded.spec.scheme) (d n p : ℕ) (S : Finset (Fin m))
    (hc : 32 ≤ c) :
    EC (InitialData.code guarded.spec.scheme d n p S) c 540 :=
  { run := fun height data => initialExec guarded f d n p S hc height data
    ok := (initialRaw f d n p S hc).ok
    same := (initialRaw f d n p S hc).same }

@[macro_inline] def initial (f : SchemeEC u) (d n p : ℕ) (S : Finset (Fin m))
    (hc : 32 ≤ c) :
    EC (InitialData.code u d n p S) c 540 :=
  Guard.call (P:=fun g : Kernel =>
      SchemeEC g.scheme → EC (InitialData.code g.scheme d n p S) c 540)
    (fun g f => initialJob g f d n p S hc)
    (Kernel.mk u) f

end SchemeEC
end Rank2.Online.Batch
