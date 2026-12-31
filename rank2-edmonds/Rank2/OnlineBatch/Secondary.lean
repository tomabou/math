import Rank2.OnlineBatch.Bundle
import Rank2.OnlineBatch.Chosen
import Rank2.OnlineBatch.Shield

/-! Numerical pencil on the retained intersection. The row labels
come from the actual cut pass and the contracted columns are obtained
by a single charged mask scan. -/
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Rank2.Online.Batch.SchemeEC
open Large Large.Batch.Secondary Listing
variable {m r c N w H D a : ℕ} {u : Scheme N w H D} {V : Wire}
    {I J : Type} [Fintype I] [Address I] [Listing I]

@[macro_inline] def partOf (F : Finset (Line m)) {p : Code V (Mat I (Line m))}
    (e : EC p c a) (hc : fee I+8 ≤ c := by decide) :
    EC (part F p) c (a+(fee I+1)+1) :=
  EC.seq e (b:=fee I+1) (by emit_ec)

@[macro_inline] def largeCorrectionRaw (f : SchemeEC u) (F : Finset (Line m))
    (I J : Type) [Fintype I] [Address I] [Listing I]
    (hi : fee I ≤ 3) (hc : 64 ≤ c) :
    EC (correction u F I J) c 64 := by
  have ht : fee (Line m) = 3 := rfl
  have hg : fee (↥F) = 1 := rfl
  let l : EC (lhs m I J) c 1 := EC.fst
  let p : EC (pole m I J) c 3 := EC.snd.seq EC.fst
  let e := f.invE (partOf F l (by omega)) (by omega)
  let a := f.mulE (partOf F p (by omega)) e (by omega)
  exact (subE p (f.mulE a l (by omega)) (by omega)).mono le_rfl (by omega)

set_option maxHeartbeats 350000 in
@[noinline, nospecialize] def largeCorrectionExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Kernel))
    (f : SchemeEC guarded.spec.scheme) (F : Finset (Line m))
    (I J : Type) [Fintype I] [Address I] [Listing I]
    (hi : fee I ≤ 3) (hc : 64 ≤ c)
    (height : K → ℕ) (data : Storage (Original m I J) K) :=
  (largeCorrectionRaw f F I J hi hc).run height data

@[noinline, nospecialize] def largeCorrectionJob (guarded : Guard (Kernel))
    (f : SchemeEC guarded.spec.scheme) (F : Finset (Line m))
    (I J : Type) [Fintype I] [Address I] [Listing I]
    (hi : fee I ≤ 3) (hc : 64 ≤ c) :
    EC (correction guarded.spec.scheme F I J) c 64 :=
  { run := fun height data => largeCorrectionExec guarded f F I J hi hc height data
    ok := (largeCorrectionRaw f F I J hi hc).ok
    same := (largeCorrectionRaw f F I J hi hc).same }

@[macro_inline] def largeCorrection (f : SchemeEC u) (F : Finset (Line m))
    (I J : Type) [Fintype I] [Address I] [Listing I]
    (hi : fee I ≤ 3) (hc : 64 ≤ c) :
    EC (correction u F I J) c 64 :=
  Guard.call (P:=fun g : Kernel =>
      SchemeEC g.scheme → EC (correction g.scheme F I J) c 64)
    (fun g f => largeCorrectionJob g f F I J hi hc)
    (Kernel.mk u) f

@[macro_inline] def constructRaw (f : SchemeEC u) (A F : Finset (Line m))
    (I J : Type) [Fintype I] [Address I] [Listing I] [DecidableEq I]
    (hi : fee I ≤ 3) (hc : 64 ≤ c) :
    EC (Large.Batch.Secondary.build u A F I J) c 256 := by
  have ht : fee (Line m) = 3 := rfl
  have hg : fee (↥F) = 1 := rfl
  have ha : fee (↥A) = 1 := rfl
  let l : EC (lhs m I J) c 1 := EC.fst
  let p : EC (pole m I J) c 3 := EC.snd.seq EC.fst
  let e := f.invE (partOf F l (by omega)) (by omega)
  let y := f.mulE (partOf F l (by omega)) e (by omega)
  let a := f.mulE (partOf F p (by omega)) e (by omega)
  let t := f.mulE (subE (ident I (by omega)) y (by omega)) l (by omega)
  let b := f.mulE a (partOf A l (by omega)) (by omega)
  let q := subE (partOf A p (by omega)) b (by omega)
  exact (EC.pair t ((f.largeCorrection F I J hi hc).pair q)).mono le_rfl (by omega)

set_option maxHeartbeats 350000 in
@[noinline, nospecialize] def constructExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Kernel))
    (f : SchemeEC guarded.spec.scheme) (A F : Finset (Line m))
    (I J : Type) [Fintype I] [Address I] [Listing I] [DecidableEq I]
    (hi : fee I ≤ 3) (hc : 64 ≤ c)
    (height : K → ℕ) (data : Storage (Original m I J) K) :=
  (constructRaw f A F I J hi hc).run height data

@[noinline, nospecialize] def constructJob (guarded : Guard (Kernel))
    (f : SchemeEC guarded.spec.scheme) (A F : Finset (Line m))
    (I J : Type) [Fintype I] [Address I] [Listing I] [DecidableEq I]
    (hi : fee I ≤ 3) (hc : 64 ≤ c) :
    EC (Large.Batch.Secondary.build guarded.spec.scheme A F I J) c 256 :=
  { run := fun height data => constructExec guarded f A F I J hi hc height data
    ok := (constructRaw f A F I J hi hc).ok
    same := (constructRaw f A F I J hi hc).same }

@[macro_inline] def construct (f : SchemeEC u) (A F : Finset (Line m))
    (I J : Type) [Fintype I] [Address I] [Listing I] [DecidableEq I]
    (hi : fee I ≤ 3) (hc : 64 ≤ c) :
    EC (Large.Batch.Secondary.build u A F I J) c 256 :=
  Guard.call (P:=fun g : Kernel =>
      SchemeEC g.scheme → EC (Large.Batch.Secondary.build g.scheme A F I J) c 256)
    (fun g f => constructJob g f A F I J hi hc)
    (Kernel.mk u) f

@[macro_inline] def secondaryRaw (f : SchemeEC u) (t : Registered m r)
    (I J : Type) [Fintype I] [Address I] [Listing I] [DecidableEq I]
    (hi : fee I ≤ 3) (hc : 64 ≤ c) :
    EC (code u t.logical I J) c (Registered.charge r+256+1) := by
  rw [code,←t.target_eq]
  refine EF'.route (view:=id) (t.packedMask 0 0 (by omega)) ?_
  exact fun F => f.construct t.part.inner F I J hi hc

set_option maxHeartbeats 350000 in
@[noinline, nospecialize] def secondaryExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Kernel))
    (f : SchemeEC guarded.spec.scheme) (t : Registered m r)
    (I J : Type) [Fintype I] [Address I] [Listing I] [DecidableEq I]
    (hi : fee I ≤ 3) (hc : 64 ≤ c)
    (height : K → ℕ) (data : Storage (Original m I J) K) :=
  (secondaryRaw f t I J hi hc).run height data

@[noinline, nospecialize] def secondaryJob (guarded : Guard (Kernel))
    (f : SchemeEC guarded.spec.scheme) (t : Registered m r)
    (I J : Type) [Fintype I] [Address I] [Listing I] [DecidableEq I]
    (hi : fee I ≤ 3) (hc : 64 ≤ c) :
    EC (code guarded.spec.scheme t.logical I J) c (Registered.charge r+256+1) :=
  { run := fun height data => secondaryExec guarded f t I J hi hc height data
    ok := (secondaryRaw f t I J hi hc).ok
    same := (secondaryRaw f t I J hi hc).same }

@[macro_inline] def secondary (f : SchemeEC u) (t : Registered m r)
    (I J : Type) [Fintype I] [Address I] [Listing I] [DecidableEq I]
    (hi : fee I ≤ 3) (hc : 64 ≤ c) :
    EC (code u t.logical I J) c (Registered.charge r+256+1) :=
  Guard.call (P:=fun g : Kernel =>
      SchemeEC g.scheme → EC (code g.scheme t.logical I J) c (Registered.charge r+256+1))
    (fun g f => secondaryJob g f t I J hi hc)
    (Kernel.mk u) f

end Rank2.Online.Batch.SchemeEC
