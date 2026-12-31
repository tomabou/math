import Rank2.OnlineBatch.Bundle
import Rank2.OnlineBatch.Turn

/-! After the first unsuccessful trial, build the secondary data
exactly on the stored intersection and pass that physical column
range to the second trial. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
set_option maxRecDepth 8192
set_option maxHeartbeats 430000
namespace Rank2.Online.Batch.FactoryEC
open Large Large.Batch Listing Polynomial
variable {d m r G k c : ℕ} {R Z : ℕ[X]} {u : Resources d m r G R Z}
variable {I J Y : Type}
    [Fintype I] [Address I] [Listing I] [Numbered I] [DecidableEq I]
    [Fintype J] [Address J] [Listing J] [DecidableEq J]
    [Fintype Y] [Address Y] [Listing Y] [DecidableEq Y]

@[macro_inline] def adapt {A B : Wire} {α : Type} {w : ℕ} {p q : Flow A B α}
    (e : EF p c w) (h : q=p) : EF q c w where
  run := e.run
  ok := by subst q;exact e.ok
  same := e.same

variable {N w H D : ℕ} {v : Scheme N w H D}

@[macro_inline] def secondaryAtRaw (f : SchemeEC v) (t : Registered m r)
    (A : Finset (Line m))
    (I J : Type) [Fintype I] [Address I] [Listing I] [DecidableEq I]
    (hf : fee I ≤ 3) (hc : 64≤c) :
    EC ((ClaimIndex.fixed t.logical).route
      fun F => Secondary.build v A F I J) c (Registered.charge r+256+1) := by
  refine EF'.route (view:=id) (t.packedMask 0 0 (by omega)) ?_
  exact fun F => f.construct A F I J hf hc

set_option maxHeartbeats 260000 in
@[noinline, nospecialize] def secondaryAtExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Kernel))
    (f : SchemeEC guarded.spec.scheme) (t : Registered m r)
    (A : Finset (Line m))
    (I J : Type) [Fintype I] [Address I] [Listing I] [DecidableEq I]
    (hf : fee I ≤ 3) (hc : 64≤c)
    (height : K → ℕ) (data : Storage (Original m I J) K) :=
  (secondaryAtRaw f t A I J hf hc).run height data

@[noinline, nospecialize] def secondaryAtJob (guarded : Guard (Kernel))
    (f : SchemeEC guarded.spec.scheme) (t : Registered m r)
    (A : Finset (Line m))
    (I J : Type) [Fintype I] [Address I] [Listing I] [DecidableEq I]
    (hf : fee I ≤ 3) (hc : 64≤c) :
    EC ((ClaimIndex.fixed t.logical).route
      fun F => Secondary.build guarded.spec.scheme A F I J) c (Registered.charge r+256+1) :=
  { run := fun height data => secondaryAtExec guarded f t A I J hf hc height data
    ok := (secondaryAtRaw f t A I J hf hc).ok
    same := (secondaryAtRaw f t A I J hf hc).same }

@[macro_inline] def secondaryAt (f : SchemeEC v) (t : Registered m r)
    (A : Finset (Line m))
    (I J : Type) [Fintype I] [Address I] [Listing I] [DecidableEq I]
    (hf : fee I ≤ 3) (hc : 64≤c) :
    EC ((ClaimIndex.fixed t.logical).route
      fun F => Secondary.build v A F I J) c (Registered.charge r+256+1) :=
  Guard.call (P:=fun g : Kernel =>
      SchemeEC g.scheme → EC ((ClaimIndex.fixed t.logical).route
      fun F => Secondary.build g.scheme A F I J) c (Registered.charge r+256+1))
    (fun g f => secondaryAtJob g f t A I J hf hc)
    (Kernel.mk v) f

noncomputable def charter (v : Scheme N w H D) (t : Registered m r)
    (A : Finset (Line m)) (d : ℕ) (I J : Type)
    [Fintype I] [Address I] [DecidableEq I] :
    Code (Dual.Input d m I J) (Turn.Input d m I J A) :=
  .pair .fst (.pair (.seq .snd .fst)
      (.pair (.seq .snd .snd) (.seq (.seq .snd .snd)
        ((ClaimIndex.fixed t.logical).route fun F => Secondary.build v A F I J))))

@[macro_inline] def attachAtRaw (f : SchemeEC v) (t : Registered m r)
    (A : Finset (Line m)) (d : ℕ) (I J : Type)
    [Fintype I] [Address I] [Listing I] [DecidableEq I]
    (hf : fee I ≤ 3) (hc : 64≤c) :
    EC (charter v t A d I J) c (Registered.charge r+280) := by
  let ep := secondaryAt f t A I J hf hc
  refine EC.mono (a:=1+(3+(3+(3+(Registered.charge r+256+1)+1)+1)+1)+1) ?_ le_rfl (by omega)
  exact EC.fst.pair ((EC.snd.seq EC.fst).pair
    ((EC.snd.seq EC.snd).pair ((EC.snd.seq EC.snd).seq ep)))

set_option maxHeartbeats 260000 in
@[noinline, nospecialize] def attachAtExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Kernel))
    (f : SchemeEC guarded.spec.scheme) (t : Registered m r)
    (A : Finset (Line m)) (d : ℕ) (I J : Type)
    [Fintype I] [Address I] [Listing I] [DecidableEq I]
    (hf : fee I ≤ 3) (hc : 64≤c)
    (height : K → ℕ) (data : Storage (Dual.Input d m I J) K) :=
  (attachAtRaw f t A d I J hf hc).run height data

@[noinline, nospecialize] def attachAtJob (guarded : Guard (Kernel))
    (f : SchemeEC guarded.spec.scheme) (t : Registered m r)
    (A : Finset (Line m)) (d : ℕ) (I J : Type)
    [Fintype I] [Address I] [Listing I] [DecidableEq I]
    (hf : fee I ≤ 3) (hc : 64≤c) :
    EC (charter guarded.spec.scheme t A d I J) c (Registered.charge r+280) :=
  { run := fun height data => attachAtExec guarded f t A d I J hf hc height data
    ok := (attachAtRaw f t A d I J hf hc).ok
    same := (attachAtRaw f t A d I J hf hc).same }

@[macro_inline] def attachAt (f : SchemeEC v) (t : Registered m r)
    (A : Finset (Line m)) (d : ℕ) (I J : Type)
    [Fintype I] [Address I] [Listing I] [DecidableEq I]
    (hf : fee I ≤ 3) (hc : 64≤c) :
    EC (charter v t A d I J) c (Registered.charge r+280) :=
  Guard.call (P:=fun g : Kernel =>
      SchemeEC g.scheme → EC (charter g.scheme t A d I J) c (Registered.charge r+280))
    (fun g f => attachAtJob g f t A d I J hf hc)
    (Kernel.mk v) f

@[macro_inline] def retryAtRaw (e : FactoryEC u k) (t : Registered m r)
    (A : Finset (Line m)) (hA : A=t.logical.A)
    (hi : Fintype.card I ≤ 4*width m) (J : Type) (ha : t.logical.Fit)
    (hf : fee I ≤ 3) (hc : allowance m r k ≤ c) :
    EF (Dual.respond u t.logical hi J ha false) c (Registered.charge r+1100) := by
  have hw := admissible hc
  have hs : Fintype.card A ≤ 4*width m := hA.symm ▸ t.logical.inner_size
  have hl := t.logical.layout ha hi hs
  let y := e.turn t J hl hf (by change fee I+1 ≤ 6;omega) hc
  have he : Dual.respond u t.logical hi J ha false =
      (Turn.run u t.logical J hl).pre (.seq .fst (charter u.full t A d I J)) := by subst A;rfl
  let eq := attachAt (c:=c) e.full t A d I J hf (by omega)
  exact adapt ((y.pre (EC.fst.seq eq)).mono le_rfl (by omega)) he

set_option maxHeartbeats 400000 in
@[noinline, nospecialize] def retryAtExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Factory d m r))
    (e : FactoryEC guarded.spec.resource k) (t : Registered m r)
    (A : Finset (Line m)) (hA : A=t.logical.A)
    (hi : Fintype.card I ≤ 4*width m) (J : Type) (ha : t.logical.Fit)
    (hf : fee I ≤ 3) (hc : allowance m r k ≤ c)
    (height : K → ℕ) (data : Storage (Both (Dual.Input d m I J) (Point m)) K) :=
  (retryAtRaw e t A hA hi J ha hf hc).run height data

@[noinline, nospecialize] def retryAtJob (guarded : Guard (Factory d m r))
    (e : FactoryEC guarded.spec.resource k) (t : Registered m r)
    (A : Finset (Line m)) (hA : A=t.logical.A)
    (hi : Fintype.card I ≤ 4*width m) (J : Type) (ha : t.logical.Fit)
    (hf : fee I ≤ 3) (hc : allowance m r k ≤ c) :
    EF (Dual.respond guarded.spec.resource t.logical hi J ha false) c (Registered.charge r+1100) :=
  { run := fun height data => retryAtExec guarded e t A hA hi J ha hf hc height data
    ok := (retryAtRaw e t A hA hi J ha hf hc).ok
    same := (retryAtRaw e t A hA hi J ha hf hc).same }

@[macro_inline] def retryAt (e : FactoryEC u k) (t : Registered m r)
    (A : Finset (Line m)) (hA : A=t.logical.A)
    (hi : Fintype.card I ≤ 4*width m) (J : Type) (ha : t.logical.Fit)
    (hf : fee I ≤ 3) (hc : allowance m r k ≤ c) :
    EF (Dual.respond u t.logical hi J ha false) c (Registered.charge r+1100) :=
  Guard.call (P:=fun g : Factory d m r =>
      FactoryEC g.resource k → EF (Dual.respond g.resource t.logical hi J ha false) c (Registered.charge r+1100))
    (fun g e => retryAtJob g e t A hA hi J ha hf hc)
    (Factory.mk u) e

@[macro_inline] def dualRaw (e : FactoryEC u k) (t : Registered m r)
    (hi : Fintype.card I ≤ 4*width m) (hj : Fintype.card J ≤ 4*width m)
    (ha : t.logical.Fit) (hf : fee I ≤ 3) (hg : fee J ≤ 3)
    (hc : allowance m r k ≤ c) :
    EF (Dual.run u t.logical hi hj ha) c (Registered.charge r+2000) := by
  let y := e.turn t J (t.logical.layout ha hi hj) hf (by omega) hc
  let p : EC (Dual.copy d m I J) c 13 := by emit_ec
  rw [Dual.run]
  refine EF'.mono (a:=(13+1+768+1+1)+(Registered.charge r+1100)+1)
    ?_ le_rfl (by omega)
  refine EF'.bind (y.pre p).keep ?_
  intro i
  cases i with
  | false => exact e.retryAt t t.part.inner t.target_eq hi J ha hf hc
  | true => exact (EF.exec EC.snd true).mono le_rfl (by omega)

set_option maxHeartbeats 400000 in
@[noinline, nospecialize] def dualExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Factory d m r))
    (e : FactoryEC guarded.spec.resource k) (t : Registered m r)
    (hi : Fintype.card I ≤ 4*width m) (hj : Fintype.card J ≤ 4*width m)
    (ha : t.logical.Fit) (hf : fee I ≤ 3) (hg : fee J ≤ 3)
    (hc : allowance m r k ≤ c)
    (height : K → ℕ) (data : Storage (Dual.Input d m I J) K) :=
  (dualRaw e t hi hj ha hf hg hc).run height data

@[noinline, nospecialize] def dualJob (guarded : Guard (Factory d m r))
    (e : FactoryEC guarded.spec.resource k) (t : Registered m r)
    (hi : Fintype.card I ≤ 4*width m) (hj : Fintype.card J ≤ 4*width m)
    (ha : t.logical.Fit) (hf : fee I ≤ 3) (hg : fee J ≤ 3)
    (hc : allowance m r k ≤ c) :
    EF (Dual.run guarded.spec.resource t.logical hi hj ha) c (Registered.charge r+2000) :=
  { run := fun height data => dualExec guarded e t hi hj ha hf hg hc height data
    ok := (dualRaw e t hi hj ha hf hg hc).ok
    same := (dualRaw e t hi hj ha hf hg hc).same }

@[macro_inline] def dual (e : FactoryEC u k) (t : Registered m r)
    (hi : Fintype.card I ≤ 4*width m) (hj : Fintype.card J ≤ 4*width m)
    (ha : t.logical.Fit) (hf : fee I ≤ 3) (hg : fee J ≤ 3)
    (hc : allowance m r k ≤ c) :
    EF (Dual.run u t.logical hi hj ha) c (Registered.charge r+2000) :=
  Guard.call (P:=fun g : Factory d m r =>
      FactoryEC g.resource k → EF (Dual.run g.resource t.logical hi hj ha) c (Registered.charge r+2000))
    (fun g e => dualJob g e t hi hj ha hf hg hc)
    (Factory.mk u) e

end Rank2.Online.Batch.FactoryEC
